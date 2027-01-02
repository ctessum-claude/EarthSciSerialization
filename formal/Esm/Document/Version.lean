import Esm.Document.Json

/-! The format version a document declares, and the constructs a version introduced
(esm-spec §2, §6.4). -/

namespace Esm.Document.Version

private def look (key : String) : Json → Option Json
  | .obj entries => (entries.find? (·.1 == key)).map Prod.snd
  | _ => none

/-- The major and minor number of the document's `esm`. -/
def declared (document : Json) : Option (Nat × Nat) :=
  match look "esm" document with
  | some (.str version) => match (version.splitOn ".").map String.toNat? with
    | some major :: some minor :: _ => some (major, minor)
    | _ => none
  | _ => none

/-- Whether version `a` comes before version `b`. -/
def older (a b : Nat × Nat) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Whether the document declares a version earlier than `major.minor`. One that declares
none, or none that can be read, does not. -/
def isBefore (major minor : Nat) (document : Json) : Bool :=
  (declared document).any (older · (major, minor))

end Esm.Document.Version
