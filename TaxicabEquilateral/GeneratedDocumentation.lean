/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import Batteries.Tactic.Lint

/-!
# Documentation for generated certificate auxiliaries

Machine-generated formula and valuation names encode numeric certificate
indices. They retain those names for reproducibility. Only the naming-style
linter is exempted; proof, type, and axiom checks still cover every declaration.
-/

public meta section

open Lean in
/-- Document generated definitions in the current module and retain reproducible numeric names. -/
def TaxicabEquilateral.documentGeneratedCertificates : CoreM Unit := do
  let env ← getEnv
  let names := env.constants.toList.filterMap fun (name, info) =>
    if (`TaxicabEquilateral.Certificates).isPrefixOf name &&
        info.isDefinition && (env.getModuleIdxFor? name).isNone
    then some name else none
  for name in names do
    addDocStringCore name
      "Generated CNF formula or valuation lookup for the kernel-checked equilateral certificate."
    let env ← IO.ofExcept <|
      Batteries.Tactic.Lint.nolintAttr.setParam (← getEnv) name #[`defsWithUnderscore]
    setEnv env
