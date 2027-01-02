import Esm.Rewrite.Imports

/-! The marks that the loader leaves on expanded applications, for the elementwise
lift to read (esm-spec §9.6.11). -/

namespace Esm.Rewrite

open Esm.Document (Json)
open Imports (get string?)

/-- The field the applied view adds to an expansion's root: `read`, the arguments
its body reads in value positions, and `unread`, those it never reads. Either may be
empty: the field also says that the node is an application's expansion. It is not
part of the document format, and flattening removes it. -/
def applicationField : String := "$application"

/-- The operator the applied view puts around an expansion that is a bare name,
which has no field of its own. It denotes its operand, and flattening
removes it. -/
def appliedNameOp : String := "$applied_name"

/-- The arguments an expansion's root records under `key`. -/
def applicationArguments (tree : Json) (key : String) : List Json :=
  match (get tree applicationField).bind (get · key) with
  | some (.arr arguments) => arguments
  | _ => []

/-- The arguments that an expansion reads in value positions (§9.6.11). -/
def valueArguments (tree : Json) : List Json := applicationArguments tree "read"

/-- The bare name an `appliedNameOp` node denotes; any other expression as it is. -/
def appliedName (tree : Json) : Json :=
  match (get tree "op").bind string?, get tree "args" with
  | some name, some (.arr [operand]) => if name == appliedNameOp then operand else tree
  | _, _ => tree

end Esm.Rewrite
