import Lean.Elab.Command
import Lean.Util.CollectAxioms
import ZilberPink

/-!
# Audit every project declaration

A clean axiom list says nothing about a theorem's hypotheses.
See CheckBKU.lean for the conjecture and the premises of the reduction.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let root := `ZilberPink
  let allow := #[``propext, ``Quot.sound, ``Classical.choice]
  let mods := env.header.moduleNames
  let mut checked := 0
  let mut proofs := 0
  let mut found : Std.HashSet Name := {}
  for i in [:mods.size] do
    let modName := mods[i]!
    if root.isPrefixOf modName then
      found := found.insert modName
      for name in env.header.moduleData[i]!.constNames do
        let some info := env.find? name | throwError "Missing declaration {name}"
        if info.isUnsafe then
          throwError "Unsafe declaration {name}"
        if let .axiomInfo _ := info then
          throwError "Axiom declared in {modName}: {name}"
        let axs ← collectAxioms name
        for ax in axs do
          unless allow.contains ax do
            throwError "Forbidden axiom {ax} in {name}"
        checked := checked + 1
        if let .thmInfo _ := info then
          proofs := proofs + 1
  unless found.contains root && proofs > 0 do
    throwError "No project proof library was audited"
  let mut sources : Std.HashSet Name := {root}
  for file in (← System.FilePath.walkDir "ZilberPink") do
    if file.extension == some "lean" then
      let path := (file.toString.dropEnd 5).toString
      let n := ((path.replace "/" ".").replace "\\" ".").toName
      sources := sources.insert n
      unless found.contains n do
        throwError "Source module {n} was not imported. Add it to ZilberPink.lean."
  for name in found do
    unless sources.contains name do
      throwError "Imported project module {name} has no source file"
  logInfo m!"Audited all {found.size} project modules."
  logInfo m!"Checked {checked} declarations including {proofs} theorem declarations."
  logInfo "Transitive axiom allowlist: propext, Quot.sound, Classical.choice."
