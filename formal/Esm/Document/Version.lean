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

/-- Whether the document declares a version earlier than `major.minor`. One that declares
none, or none that can be read, does not. -/
def isBefore (major minor : Nat) (document : Json) : Bool :=
  (declared document).any fun (a, b) => a < major || (a == major && b < minor)

/-- Whether a model, or an inline subsystem of it, has the field. A mount's own fields are
in another file. -/
partial def hasField (key : String) (model : Json) : Bool :=
  (look "ref" model).isNone && ((look key model).isSome ||
    match look "subsystems" model with
    | some (.obj children) => children.any (hasField key ·.2)
    | _ => false)

/-- esm-spec §6.4: a model's `placeholder` arrives at 2.8.0. -/
def placeholderTooOld (document : Json) : Bool :=
  isBefore 2 8 document && match look "models" document with
    | some (.obj models) => models.any (hasField "placeholder" ·.2)
    | _ => false

end Esm.Document.Version
