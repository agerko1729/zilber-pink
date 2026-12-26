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
  let mut checked : Std.HashSet Name := {}
  let mut repeated := 0
  let mut proofs := 0
  let mut pending : Array Name := #[]
  let mut found : Std.HashSet Name := {}
  for i in [:mods.size] do
    let modName := mods[i]!
    if root.isPrefixOf modName then
      found := found.insert modName
      let data := env.header.moduleData[i]!
      unless data.constNames.size == data.constants.size do
        throwError "Incomplete list of declarations in {modName}"
      for name in data.constNames, entry in data.constants do
        unless name == entry.name do
          throwError "Inconsistent declaration name in {modName}"
        if entry.isUnsafe then throwError "Unsafe declaration {name}"
        if let .axiomInfo _ := entry then
          throwError "Axiom declared in {modName}: {name}"
        let some info := env.checked.get.find? name | throwError "Missing declaration {name}"
        -- A generated equation can occur in several modules. Check each
        -- alternative proof against the same axiom policy as the one
        -- selected on import. Count distinct declarations by kernel name.
        if let .thmInfo t := entry then
          let .thmInfo canonical := info | throwError "Conflicting declaration {name}"
          unless canonical.type == t.type && canonical.levelParams == t.levelParams do
            throwError "Conflicting theorem statements for {name}"
          if canonical.value != t.value then
            pending := pending ++ t.value.getUsedConstants
        if checked.contains name then
          let .thmInfo _ := entry | throwError "Repeated non-theorem {name}"
          repeated := repeated + 1
          continue
        pending := pending.push name
        let axs ← collectAxioms name
        for ax in axs do
          unless allow.contains ax do
            throwError "Forbidden axiom {ax} in {name}"
        checked := checked.insert name
        if let .thmInfo _ := info then
          proofs := proofs + 1
  unless found.contains root && proofs > 0 do
    throwError "No project proof library was audited"
  -- A cached axiom list can come from a different module than the
  -- selected proof. Walk the actual kernel declarations as well.
  let mut visited : Std.HashSet Name := {}
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    if visited.contains name then continue
    visited := visited.insert name
    let some c := env.checked.get.find? name | throwError "Missing dependency {name}"
    if c.isUnsafe then throwError "Unsafe dependency {name}"
    if let .axiomInfo _ := c then
      unless allow.contains name do throwError "Forbidden axiom in proof closure: {name}"
    for dep in c.getUsedConstantsAsSet.toArray do
      unless visited.contains dep do pending := pending.push dep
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
  logInfo m!"Checked {checked.size} distinct declarations including {proofs} distinct theorems."
  logInfo m!"Repeated theorem entries with matching types: {repeated}."
  logInfo m!"Traced {visited.size} distinct kernel declarations including dependencies."
  logInfo "Transitive axiom allowlist: propext, Quot.sound, Classical.choice."
