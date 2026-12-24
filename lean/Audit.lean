/- Appended to a generated file importing every ATG module by check-axioms.sh. -/
open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

elab "#audit_atg" : command => do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let names := env.constants.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | some idx =>
      let modName := modules[idx.toNat]!
      if (`ATG).isPrefixOf modName then acc.push name else acc
    | none => acc
  if names.isEmpty then
    throwError "No ATG declarations to audit"
  let names := names.qsort Name.lt
  let mut failures : Nat := 0
  for name in names do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowedAxioms.contains ax do
        logError m!"{name} depends on forbidden axiom {ax}"
        failures := failures + 1
  logInfo m!"Audited {names.size} declarations; {failures} forbidden axiom dependencies."

elab "#audit_decl " id:ident : command => do
  let name := id.getId
  let env ← getEnv
  unless (env.find? name).isSome do
    throwError "Missing exact declaration: {name}"
  let axioms ← Lean.collectAxioms name
  logInfo m!"Requested {name}: {axioms.toList}"
  for ax in axioms do
    unless allowedAxioms.contains ax do
      logError m!"{name} depends on forbidden axiom {ax}"

#audit_atg
