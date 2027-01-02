import Esm.Document.Render
import Esm.Scoping.Expressions

/-! # What the validity rules read of a document

The rules of `Esm/Validity` say when a document that satisfies the schema is valid,
and which error code an invalid one gives (esm-spec §4.9, CONFORMANCE_SPEC §7.1).
They read a *resolved* document: imports and mounts have been read in (§4.7, §9.7), so
every component is in the document itself. This file lists the components of a
document, the names they declare, and the form of a finding. -/

namespace Esm.Validity

open Esm.Document (Json)
open Esm.Rewrite.Imports (Entries entries get objectFields string? strings)
open Esm.Flatten (Registry qualifyRef)
open Esm.Scoping (documentCoordinates dotted)

/-- One error of a document. -/
structure Finding where
  /-- The error code (CONFORMANCE_SPEC §7.1). -/
  code : String
  /-- The place of the error, as the keys and positions from the root of the document. -/
  path : List String
  /-- What the error is about: `variable`, `species`, `cycle`, … -/
  details : Entries := []
  /-- The qualified names the message of the error must contain (CONFORMANCE_SPEC §7.2). -/
  names : List String := []
  deriving Repr

/-- A path as a JSON Pointer (RFC 6901). In a key, `~` is written `~0` and `/` is
written `~1`. -/
def pointer (path : List String) : String :=
  String.join (path.map fun key => "/" ++ (key.replace "~" "~0").replace "/" "~1")

#guard pointer ["models", "A/B", "variables", "x~y"] == "/models/A~1B/variables/x~0y"
#guard pointer [] == ""

/-- The elements of a list field with their positions, as path segments. -/
def items (node : Json) (key : String) : List (Json × String) :=
  match get node key with
  | some (.arr values) => values.zipIdx.map fun (value, index) => (value, toString index)
  | _ => []

/-- A field that is present and is not `null`. -/
def field? (node : Json) (key : String) : Option Json :=
  match get node key with
  | some .null => none
  | value => value

/-- The declared index sets of a variable: `[]` when its `shape` is omitted, `null` or
empty, which all declare a scalar (§6.3.2). -/
def shapeOf (declaration : Json) : List String :=
  ((get declaration "shape").map strings).getD []

/-- A model or reaction system, top level or a subsystem at any depth. -/
structure Component where
  reaction : Bool
  /-- The keys that name it in a scoped reference (§4.6): `["A", "B"]` for `A.B`. -/
  path : List String
  /-- Where it is in the document. -/
  location : List String
  node : Json

/-- The name of a component in a message, `A.B`. -/
def Component.name (component : Component) : String := dotted component.path

/-- A name of the component, qualified (CONFORMANCE_SPEC §7.2). -/
def Component.qualify (component : Component) (name : String) : String :=
  Esm.Flatten.scopedName component.name name

/-- A place inside the component. -/
def Component.at (component : Component) (rest : List String) : List String :=
  component.location ++ rest

private theorem mem_of_lookup {key : String} {value : Json} {fields : Entries}
    (found : fields.lookup key = some value) : (key, value) ∈ fields := by
  induction fields with
  | nil => simp at found
  | cons head tail ih =>
    obtain ⟨name, first⟩ := head
    rw [List.lookup_cons] at found
    split at found
    · rename_i same
      obtain rfl := eq_of_beq same
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih found)

private theorem entry_smaller {node : Json} {key : String} {entry : String × Json}
    (member : entry ∈ entries node key) : sizeOf entry.2 < sizeOf node := by
  unfold entries at member
  cases found : get node key with
  | none => simp [found] at member
  | some block =>
    simp only [found, Option.map_some, Option.getD_some] at member
    unfold Esm.Rewrite.Imports.get at found
    cases node with
    | obj fields =>
      have outer := List.sizeOf_lt_of_mem (mem_of_lookup found)
      cases block with
      | obj inner =>
        have here := List.sizeOf_lt_of_mem member
        obtain ⟨name, value⟩ := entry
        simp only [objectFields, Json.obj.sizeOf_spec, Prod.mk.sizeOf_spec] at outer here ⊢
        omega
      | _ => simp [objectFields] at member
    | _ => simp [objectFields] at found

/-- A component and its `subsystems`, at every depth, parents first. A subsystem that
has `species` is a reaction system. -/
def Component.withSubsystems (component : Component) : List Component :=
  component :: (entries component.node "subsystems").attach.flatMap fun child =>
    withSubsystems {
      reaction := (get child.val.2 "species").isSome
      path := component.path ++ [child.val.1]
      location := component.location ++ ["subsystems", child.val.1]
      node := child.val.2 }
termination_by sizeOf component.node
decreasing_by exact entry_smaller child.property

/-- The top-level components: the models, then the reaction systems. -/
def topLevel (document : Json) : List Component :=
  (entries document "models").map (fun (name, node) => ⟨false, [name], ["models", name], node⟩) ++
    (entries document "reaction_systems").map fun (name, node) =>
      ⟨true, [name], ["reaction_systems", name], node⟩

/-- Every component of a document. -/
def components (document : Json) : List Component :=
  (topLevel document).flatMap Component.withSubsystems

/-- The maps in which a component declares names: a model has `variables`, a reaction
system `species` and `parameters`. -/
def Component.declarationMaps (component : Component) : List String :=
  if component.reaction then ["species", "parameters"] else ["variables"]

/-- Whether a component declares a name itself. -/
def Component.declaresName (component : Component) (name : String) : Bool :=
  component.declarationMaps.any fun key => ((entries component.node key).lookup name).isSome

/-- One declared name. -/
structure Declared where
  owner : Component
  /-- The map it is declared in. -/
  section_ : String
  name : String
  declaration : Json

/-- The names a component declares, in document order. -/
def Component.declares (component : Component) : List Declared :=
  component.declarationMaps.flatMap fun key =>
    (entries component.node key).map fun (name, declaration) => ⟨component, key, name, declaration⟩

def Declared.path (declared : Declared) : List String :=
  declared.owner.at [declared.section_, declared.name]

def Declared.qualified (declared : Declared) : String := declared.owner.qualify declared.name

def Declared.shape (declared : Declared) : List String := shapeOf declared.declaration

/-- A parameter, of a model or of a reaction system. -/
def Declared.isParameter (declared : Declared) : Bool :=
  declared.section_ == "parameters" ||
    (declared.section_ == "variables" && (get declared.declaration "type" >>= string?) == some "parameter")

/-- The name of the independent variable (§11.3). -/
def timeName (document : Json) : String :=
  (Esm.Document.independentVariable? document).getD "t"

/-- The names that `callback` coupling entries inject, which count as declared (§4.9.5). -/
def callbackNames (document : Json) : List String :=
  (items document "coupling").flatMap fun (entry, _) =>
    (items ((get entry "config").getD .null) "callback_variables").filterMap fun (injected, _) =>
      get injected "name" >>= string?

/-- A document with its name tables. -/
structure Scope where
  document : Json
  components : List Component
  declared : Std.HashMap String Declared
  registry : Registry
  callbacks : List String
  /-- The declared axes. -/
  indexSets : Std.HashMap String Json

def Scope.time (scope : Scope) : String := scope.registry.time

/-- The name tables of a document. `views` are forms of the document whose `dim` and
`wrt` fields also name coordinates (§4.9.1): the document as written, and with its
operator calls expanded. -/
def Scope.of (document : Json) (views : List Json) : Scope :=
  let parts := Validity.components document
  let declared := parts.flatMap Component.declares
  let time := timeName document
  { document, components := parts
    declared := Std.HashMap.ofList (declared.map fun entry => (entry.qualified, entry))
    registry := Registry.ofSets (parts.map (·.path)) (declared.map (·.qualified))
      (views.flatMap (documentCoordinates · time)) time
    callbacks := callbackNames document
    indexSets := Std.HashMap.ofList (entries document "index_sets") }

/-- The declaration a reference written in `component` names (§4.6). A name that is the
independent variable, a coordinate or nothing at all has none. -/
def Scope.find (scope : Scope) (component : Component) (name : String) : Option Declared :=
  if name == scope.time then none
  else (qualifyRef scope.registry component.path [] name).bind (scope.declared[·]?)

/-- A name as a message quotes it: the full path of a name read inside `component`, and
an absolute reference as written (CONFORMANCE_SPEC §7.2). -/
def Scope.quote (scope : Scope) (component : Component) (name : String) : String :=
  if Esm.Flatten.isLocalWith scope.registry.hasComponent component.path name then component.qualify name
  else name

end Esm.Validity
