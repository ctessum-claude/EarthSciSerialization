import Adapter.Doc
import Adapter.OrderedJson
import Esm.Document.Source.MarkdownDoc
import Esm.Document.Source.TypstDoc
import Esm.Validity.Versions

/-! The step that every loader applies to each file it reads, after parsing. -/

namespace Adapter.SourceFile

open Esm.Document (Json)
open Esm.Rewrite.Imports (Failure)

/-- A parsed file in the spelling the loaders work on, or its refusal
(`Esm.Validity.fileFault`): the file is held to the version it declares itself. -/
def accept (raw : Json) (root : Bool := false) : Except Failure Json :=
  match Esm.Validity.fileFault root raw with
  | some fault => .error ⟨fault.code, Esm.Validity.pointer fault.path⟩
  | none => .ok (Doc.spellRules false raw (omitFaqDefaults := false) (foldConst := false))

/-- Parse the text of a file, in the form its extension names. -/
def parse (path : System.FilePath) (text : String) : Except String Json :=
  match path.extension with
  | some "md" => match Esm.Document.Source.Md.parseMd text with
    | some document => .ok document
    | none => .error "invalid ESM Markdown"
  | some "typ" => match Esm.Document.Source.Typ.parseTyp text with
    | some document => .ok document
    | none => .error "invalid ESM Typst"
  | _ => OrderedJson.parse text

end Adapter.SourceFile
