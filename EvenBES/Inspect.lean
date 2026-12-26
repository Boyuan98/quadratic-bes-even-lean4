import TemplateAll
import Lean
open Lean

/-! A read-only audit of the imported declarations.  This file is a test,
    not part of the import closure of TemplateAll. -/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "ax"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let localFiles : Std.HashSet String := .ofArray ((← System.FilePath.readDir ".").map (·.fileName))
  let mut names : NameSet := {}
  let mut source : NameMap Name := {}
  let mut modules := 0
  let mut total := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if localFiles.contains (m.toString ++ ".lean") then
      modules := modules + 1
      let cs := env.header.moduleData[i]!.constNames
      IO.println s!"MOD\t{m}\t{cs.size}"
      for c in cs do
        if let some old := source.find? c then
          IO.println s!"DUP\t{old}\t{m}\t{c}"
        names := names.insert c
        source := source.insert c m
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for c in names.toArray.qsort Name.lt do
    let some ci := env.find? c | throwError "missing declaration {c}"
    if c == `BES.theorem11Standalone then
      if ci.type.hasFVar || ci.type.hasMVar then
        throwError "the main target is not closed"
      for d in ci.type.getUsedConstantsAsSet.toArray.qsort Name.lt do
        if names.contains d then
          throwError "the main target type depends on project declaration {d}"
        IO.println s!"TYP\t{d}"
    if c == `BES.Revision.alternateStandalone then
      if ci.type.hasFVar || ci.type.hasMVar then
        throwError "the alternative target is not closed"
      for d in ci.type.getUsedConstantsAsSet.toArray.qsort Name.lt do
        if names.contains d then
          throwError "the alternative target type depends on project declaration {d}"
        IO.println s!"ALT\t{d}"
    if let some loc ← findDeclarationRanges? c then
      IO.println s!"LOC\t{c}\t{loc.selectionRange.pos.line}\t{loc.range.endPos.line}"
    let axs ← collectAxioms c
    let some m := source.find? c | throwError "no module for {c}"
    let kind := kindOf ci
    if kind == "ax" || !axs.all allowed.contains then
      throwError "declaration refused {c} in {m} [{kind}], compiler flag={ci.isUnsafe}, dependencies={axs}"
    let uses := String.intercalate "," (axs.toList.map (·.toString))
    IO.println s!"DEC\t{m}\t{kind}\t{c}\t{ci.isUnsafe}\t{uses}"
    for d in ci.getUsedConstantsAsSet.toArray.qsort Name.lt do
      if d != c && names.contains d then
        IO.println s!"REF\t{c}\t{d}"
    total := total + 1
  IO.println s!"PASS\t{modules}\t{total}"
