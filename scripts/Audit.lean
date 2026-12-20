/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

import all TaxicabEquilateral
import all TaxicabEquilateral.Midset
import all TaxicabEquilateral.Basic
import all TaxicabEquilateral.OrderConstraints
import all TaxicabEquilateral.CoordinateReduction
import all TaxicabEquilateral.FourPoint
import all TaxicabEquilateral.GeneratedDocumentation
import all TaxicabEquilateral.SatCertificate
import all TaxicabEquilateral.Certificate
import all TaxicabEquilateral.Certificates.Two
import all TaxicabEquilateral.Certificates.Three
import all TaxicabEquilateral.Certificates.FourProof00
import all TaxicabEquilateral.Certificates.FourProof01
import all TaxicabEquilateral.Certificates.FourProof02
import all TaxicabEquilateral.Certificates.FourProof03
import all TaxicabEquilateral.Certificates.FourProof04
import all TaxicabEquilateral.Certificates.FourProof05
import all TaxicabEquilateral.Certificates.FourProof06
import all TaxicabEquilateral.Certificates.FourProof07
import all TaxicabEquilateral.Certificates.FourProof08
import all TaxicabEquilateral.Certificates.FourProof09
import all TaxicabEquilateral.Certificates.FourProof10
import all TaxicabEquilateral.Certificates.Four
import all TaxicabEquilateral.LowDimensional
import all TaxicabEquilateral.Analytic.Clipping
import all TaxicabEquilateral.Analytic.Energy
import all TaxicabEquilateral.Analytic.Cuts
import all TaxicabEquilateral.Analytic.CoordinateTest
import all TaxicabEquilateral.Analytic.Dirichlet
import all TaxicabEquilateral.Analytic.TestFunctions
import all TaxicabEquilateral.Analytic.EndpointTest
import all TaxicabEquilateral.Analytic.Scalar
import all TaxicabEquilateral.Analytic.SpanTest
import all TaxicabEquilateral.Analytic.CoordinateBounds
import all TaxicabEquilateral.Analytic.Accounting
import all TaxicabEquilateral.Analytic.ResidualAccounting
import all TaxicabEquilateral.Analytic.Averaging
import all TaxicabEquilateral.Analytic.ScalarReduction
import all TaxicabEquilateral.HigherDimensional
import Lean

/-!
# Audit project proofs

Check transitive axiom dependencies of every declaration defined by a project
module, including the general-purpose lemmas in `Metric` and `IsometryEquiv`.
Module ownership, rather than namespace alone, keeps extracted lemmas in scope.
Explicit `import all` is required for each project module: it is not transitive,
and ordinary imports can hide unused private declarations from the environment.
-/

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  for imported in env.header.modules do
    if (`TaxicabEquilateral).isPrefixOf imported.module && !imported.importAll then
      throwError "Project module {imported.module} is missing an explicit `import all`"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  let mut extracted : Nat := 0
  for (name, _) in env.constants.toList do
    let ownedModule := match env.getModuleIdxFor? name with
      | some idx => (`TaxicabEquilateral).isPrefixOf env.header.moduleNames[idx]!
      | none => false
    let ownedNamespace := (`TaxicabEquilateral).isPrefixOf (privateToUserName name)
    if ownedModule || ownedNamespace then
      checked := checked + 1
      if !ownedNamespace then
        extracted := extracted + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on unapproved axiom {axiomName}"
  if checked == 0 then
    throwError "No project declarations found; refusing an empty audit"
  logInfo m!"Axiom audit passed for {checked} project declarations \
    ({extracted} outside the project namespace)."
