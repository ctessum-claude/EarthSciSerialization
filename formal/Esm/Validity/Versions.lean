import Esm.Closed.Datetime.Calendar
import Esm.Validity.Bounds

/-! # Version gates, and the `solver` block

A file may hold only what the format version it declares has (esm-spec §4.7, "Save-time
version floors"). Each file of an assembly is held to its own version. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get string?)
open Esm.Scoping (opName)

/-! ## Removed spellings -/

/-- The operators that the format no longer has (§4.2, "Removed ops"). -/
def removedOps : List String :=
  ["arrayop", "aggregate", "fn", "table_lookup", "skolem", "rank", "argmin", "argmax",
    "intersect_polygon", "polygon_intersection_area"]

/-- The place of the first node that satisfies a test, parents first, in document order. -/
partial def firstPlace (test : Json → Bool) (tree : Json) : Option (List String) :=
  if test tree then some []
  else match tree with
    | .obj fields => fields.findSome? fun (key, value) => (firstPlace test value).map (key :: ·)
    | .arr values => values.zipIdx.findSome? fun (value, index) =>
        (firstPlace test value).map (toString index :: ·)
    | _ => none

/-- A field of the document at a fixed place. -/
def fieldPlace (path : List String) (document : Json) : Option (List String) :=
  (path.foldlM get document).map fun _ => path

/-- A file with a removed operator, or with the removed block `function_tables`, is refused
by name, whatever version it declares (`removed_op`). -/
def removedFault (document : Json) : Option Finding :=
  ((fieldPlace ["function_tables"] document).orElse fun _ =>
    firstPlace (fun node => (opName node).any removedOps.contains) document).map fun path =>
      ⟨"removed_op", path, [], []⟩

/-! ## Version gates -/

/-- The version `major.minor.patch` that a file declares in `esm`. -/
def declaredVersion (document : Json) : Option (List Nat) := do
  let parts ← ((← get document "esm" >>= string?).splitOn ".").mapM (·.toNat?)
  guard (parts.length == 3)
  return parts

/-- The place of the first bound that satisfies a test. -/
def firstBound (test : Json → Bool) (document : Json) : Option (List String) :=
  ((components document).flatMap Component.declares).findSome? fun declared =>
    (Esm.Rewrite.Imports.objectFields declared.declaration).findSome? fun (key, value) =>
      if (key == "lb" || key == "ub") && test value then some (declared.path ++ [key]) else none

/-- A construct with the version that brought it. -/
structure Gate where
  since : List Nat
  code : String
  /-- The place of its first use in a file. -/
  place : Json → Option (List String)

/-- **The version that each gated construct needs**, in every file of an assembly. -/
def gates : List Gate := [
  ⟨[1, 1, 0], "solver_version_too_old", fieldPlace ["solver"]⟩,
  ⟨[1, 1, 0], "faq_version_too_old", firstPlace fun node => opName node == some "faq"⟩,
  ⟨[1, 2, 0], "const_units_version_too_old", firstPlace fun node =>
    (opName node).isSome && (get node "units").isSome⟩,
  ⟨[2, 1, 0], "variable_bounds_version_too_old", firstBound fun _ => true⟩,
  ⟨[2, 7, 0], "variable_bounds_version_too_old", firstBound fun bound => bound matches .obj _⟩,
  ⟨[2, 6, 0], "special_function_version_too_old", firstPlace fun node =>
    (opName node).any ["gamma", "loggamma", "erf", "erfc"].contains⟩,
  ⟨[2, 8, 0], "placeholder_version_too_old", fun document => (components document).findSome? fun part =>
    (get part.node "placeholder").map fun _ => part.at ["placeholder"]⟩]

/-- The gates of the document that is loaded only. The `solver` block of a mounted file
plays no part (§2.2.4), so what it holds is not gated. -/
def rootGates : List Gate := [
  ⟨[1, 3, 0], "solver_external_version_too_old", fieldPlace ["solver", "external"]⟩,
  ⟨[1, 3, 0], "solver_time_span_version_too_old", fieldPlace ["solver", "time_span"]⟩]

/-- The first of some gates that a file does not pass. -/
def versionFault (gates : List Gate) (document : Json) : Option Finding := do
  let version ← declaredVersion document
  gates.findSome? fun gate =>
    if version < gate.since then (gate.place document).map fun path => ⟨gate.code, path, [], []⟩
    else none

/-- **A file passes the gates exactly when each gated construct it holds is in the version
it declares.** -/
theorem versionFault_eq_none_iff (gates : List Gate) (document : Json) (version : List Nat)
    (declares : declaredVersion document = some version) :
    versionFault gates document = none ↔
      ∀ gate ∈ gates, version < gate.since → gate.place document = none := by
  simp only [versionFault, declares, Option.bind_eq_bind, Option.bind_some, List.findSome?_eq_none_iff]
  refine forall₂_congr fun gate _ => ?_
  split
  · simp_all
  · rename_i old
    exact ⟨fun _ older => absurd older old, fun _ => rfl⟩

/-- What a loader checks of each file it reads, before anything else of the file. `root`:
whether it is the document that is loaded, not one that it mounts or imports. -/
def fileFault (root : Bool) (document : Json) : Option Finding :=
  (removedFault document).orElse fun _ =>
    versionFault (if root then gates ++ rootGates else gates) document

/-! ## The `solver` block (§2.2) -/

/-- The digits of a fixed-width field. -/
private def digits? (text : List Char) : Option Nat :=
  if !text.isEmpty && text.all Char.isDigit then
    some (text.foldl (fun value digit => 10 * value + (digit.toNat - '0'.toNat)) 0)
  else none

/-- The offset from UTC in seconds: `Z`, `z`, or `±hh:mm`. -/
private def offset? : List Char → Option Int
  | ['Z'] | ['z'] => some 0
  | [sign, h1, h2, ':', m1, m2] => do
    let hours ← digits? [h1, h2]
    let minutes ← digits? [m1, m2]
    guard ((sign == '+' || sign == '-') && hours < 24 && minutes < 60)
    let seconds : Int := hours * 3600 + minutes * 60
    return if sign == '-' then -seconds else seconds
  | _ => none

/-- The instant of an RFC 3339 date-time, in seconds from the POSIX epoch, without leap
seconds: `YYYY-MM-DD`, `T` or `t`, `hh:mm:ss`, an optional fraction, and an offset. None
when it names no day of the calendar. -/
def instant? (text : String) : Option Rat :=
  match text.toList with
  | y1 :: y2 :: y3 :: y4 :: '-' :: o1 :: o2 :: '-' :: d1 :: d2 :: t :: h1 :: h2 :: ':' :: m1 :: m2 ::
      ':' :: s1 :: s2 :: rest => do
    let date : Esm.Closed.Datetime.Date :=
      ⟨← digits? [y1, y2, y3, y4], ← digits? [o1, o2], ← digits? [d1, d2]⟩
    guard (t == 'T' || t == 't')
    guard (1 ≤ date.month && date.month ≤ 12 && 1 ≤ date.day &&
      date.day ≤ Esm.Closed.Datetime.monthLength (Esm.Closed.Datetime.isLeapYear date.year) date.month)
    let hours ← digits? [h1, h2]
    let minutes ← digits? [m1, m2]
    let seconds ← digits? [s1, s2]
    guard (hours < 24 && minutes < 60 && seconds < 60)
    let (fraction, zone) ← match rest with
      | '.' :: more =>
        let digits := more.takeWhile Char.isDigit
        (digits? digits).map fun value => ((value : Rat) / 10 ^ digits.length, more.drop digits.length)
      | _ => some ((0 : Rat), rest)
    let whole : Int := Esm.Closed.Datetime.daysFromCivil date * 86400 + hours * 3600 + minutes * 60 + seconds
    return whole - (← offset? zone) + fraction
  | _ => none

#guard instant? "1970-01-02T00:00:00Z" == some 86400
#guard instant? "1970-01-01T01:00:00.5+01:00" == some (1 / 2)
#guard instant? "2019-02-30T00:00:00Z" == none

/-- The time origin of a document (§2.2.7): the instant of `reference_time` of its
temporal domain, else of `start`, else the POSIX epoch. The first key that is present
decides, also when its value cannot be read. -/
def timeOrigin (document : Json) : Option Rat :=
  let temporal := ((get document "domain").bind (get · "temporal")).getD .null
  match (get temporal "reference_time").orElse fun _ => get temporal "start" with
  | some origin => string? origin >>= instant?
  | none => some 0

/-- The value of a bound of `time_span`, in seconds of the independent variable. -/
def spanBound (document bound : Json) : Option Rat :=
  match bound with
  | .num value => some (numberValue value)
  | .str text => do return (← instant? text) - (← timeOrigin document)
  | _ => none

/-- The checks of the `solver` block of the document that is loaded; a mounted file's own
block plays no part. `external` holds no `${` (§2.2.6). The bounds of `time_span` can be
read, and its `end` is after its `start` (§2.2.7). -/
def solverFindings (document : Json) : List Finding :=
  let solver := (get document "solver").getD .null
  let external := if (get solver "external" >>= string?).any fun text => (text.splitOn "${").length > 1 then
      [⟨"solver_external_unresolved", ["solver", "external"], [], []⟩]
    else []
  let span := match get solver "time_span" with
    | none => []
    | some span =>
      let bound (key : String) := get span key >>= spanBound document
      match bound "start", bound "end" with
      | some start, some stop => if start < stop then []
          else [⟨"solver_time_span_invalid", ["solver", "time_span"], [], []⟩]
      | _, _ => [⟨"solver_time_span_invalid", ["solver", "time_span"], [], []⟩]
  external ++ span

end Esm.Validity
