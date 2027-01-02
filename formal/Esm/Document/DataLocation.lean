import Esm.Rewrite.Imports

/-! # Binding the location of a data source at a mount (esm-spec §4.7, "`url_substitutions`")

A mount edge gives text for the bare placeholders `{name}` in the `url_template` and the
`mirrors` of the document it mounts. -/

namespace Esm.Document.DataLocation

open Esm.Rewrite.Imports (Entries Failure entries get string?)

/-- The path segments with `.` and `..` removed (RFC 3986 §5.2.4). -/
def withoutDots (segments : List String) : List String :=
  (segments.zipIdx.foldl (init := []) fun kept (segment, index) =>
    let last := index + 1 == segments.length
    if segment == "." then (if last then "" :: kept else kept)
    else if segment == ".." then (if last then "" :: kept.drop 1 else kept.drop 1)
    else segment :: kept).reverse

/-- A location with a scheme, with the dot segments of its path removed. Its query and
fragment stay as they are. -/
def normalized (location : String) : String :=
  match location.splitOn "://" with
  | scheme :: first :: more =>
    let rest := "://".intercalate (first :: more)
    let body := rest.takeWhile fun c => c != '?' && c != '#'
    let tail := rest.drop body.toString.length
    match body.toString.splitOn "/" with
    | authority :: path =>
      scheme ++ "://" ++ "/".intercalate (authority :: withoutDots path) ++ tail.toString
    | [] => location
  | _ => location

#guard normalized "file:///a/b/../c.parquet" == "file:///a/c.parquet"
#guard normalized "https://h/a/../../b?q=../x" == "https://h/b?q=../x"

/-- The placeholder of a name: a C identifier in braces. -/
def placeholder? (name : String) : Option String :=
  match name.toList with
  | first :: rest =>
    if (first.isAlpha || first == '_') && rest.all (fun c => c.isAlphanum || c == '_') then
      some ("{" ++ name ++ "}")
    else none
  | [] => none

/-- One location with the values of an edge in it. A placeholder that leads the location
is the edge's own location, so `anchor` resolves its value against the directory of the
mounting document. Any other is text. -/
def bind (anchor : String → Except Failure String) (values : List (String × String))
    (location : String) : Except Failure String := do
  let fill (text : String) := values.foldl (fun text (name, value) => text.replace ("{" ++ name ++ "}") value) text
  match values.find? fun (name, _) => location.startsWith ("{" ++ name ++ "}") with
  | some (name, value) =>
    return normalized ((← anchor value) ++ fill (location.drop (name.length + 2)).toString)
  | none => return normalized (fill location)

/-- The locations of a data source: its `url_template` and its `mirrors`. -/
def locations (source : Json) : List String :=
  let access := (get source "source").getD .null
  (get access "url_template" >>= string?).toList ++
    match get access "mirrors" with
    | some (.arr mirrors) => mirrors.filterMap string?
    | _ => []

/-- The `url_substitutions` of an edge. Each value is text without `{`, `}`, `?` or `#`
(`data_source_url_unresolved`), and each name is a placeholder of some location of the
mounted document's data sources (`url_substitution_unknown_name`). -/
def readSubstitutions (edge : Json) (sources : Entries) : Except Failure (List (String × String)) :=
  (entries edge "url_substitutions").mapM fun (name, value) => do
    let .str text := value | throw ⟨"data_source_url_unresolved", name⟩
    if text.any ['{', '}', '?', '#'].contains then throw ⟨"data_source_url_unresolved", s!"{name}: {text}"⟩
    let known := (placeholder? name).any fun written =>
      (sources.flatMap (locations ·.2)).any fun location => (location.splitOn written).length > 1
    unless known do throw ⟨"url_substitution_unknown_name", name⟩
    return (name, text)

end Esm.Document.DataLocation
