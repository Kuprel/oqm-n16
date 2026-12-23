import N16

/-! Audits every declaration of the package, private declarations and generated helpers included.
Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed; anything
else, such as `sorry` or `native_decide`, is an error. Run with `lake env lean Audit.lean`. -/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nModules := 0
  let mut nDecls := 0
  let mut nTheorems := 0
  for mod in env.header.modules, data in env.header.moduleData do
    unless (`N16).isPrefixOf mod.module do continue
    nModules := nModules + 1
    for n in data.constNames, ci in data.constants do
      nDecls := nDecls + 1
      if ci.isTheorem then nTheorems := nTheorems + 1
      if let .axiomInfo _ := ci then throwError "New axiom {n}"
      for ax in ← collectAxioms n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{n} depends on {ax}"
  if nTheorems == 0 then throwError "No project theorems found"
  IO.println s!"Checked {nDecls} declarations in {nModules} modules, including {nTheorems} theorems."

/-! The statements cited in the paper. -/

#print axioms N16.vacuum_bell_correlations
#print axioms N16.wedge_violation
#print axioms N16.one_lt_bellCorrelation_wedges
#print axioms N16.one_lt_bellCorrelation_doubleCones
#print axioms N16.localAlgebra_commute
#print axioms N16.freeFieldVacuum_exists

#check @N16.vacuum_bell_correlations
