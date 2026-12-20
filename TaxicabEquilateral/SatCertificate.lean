/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import Mathlib.Tactic.Sat.FromLRAT
public import TaxicabEquilateral.GeneratedDocumentation

/-!
# Ordinary proof-term reconstruction of segmented SAT certificates

The solver is untrusted. Mathlib reconstructs every LRAT inference, and Lean's
kernel checks each intermediate theorem. Named formula subtrees keep checking
within the memory cap. This module is independent of the geometric encoding.
-/

public meta section

namespace TaxicabEquilateral.Certificate

open Lean Meta Elab Mathlib.Tactic.Sat
open Lean.Elab.Term (TermElabM evalTerm)

/-- Decode the literal list of a previously kernel-checked clause theorem. -/
partial def clauseLiterals (e : Expr) : Except String (Array Int) := do
  if e.isConstOf ``Sat.Clause.nil then return #[]
  unless e.getAppFn.isConstOf ``Sat.Clause.cons do throw "Not a clause expression"
  let l := e.appFn!.appArg!
  let some n := l.appArg!.rawNatLit? | throw "Not a literal index"
  let value : Int := n + 1
  let value := if l.appFn!.isConstOf ``Sat.Literal.pos then value else -value
  return #[value] ++ (← clauseLiterals e.appArg!)

/-- Small named subformulas prevent repeated expansion of the whole CNF during checking. -/
partial def namedFormula (name : Name) (arr : Array (Array Int))
    (start stop : Nat) : TermElabM Expr := do
  let nodeName := name ++ Name.mkSimple s!"formula_{start}_{stop}"
  if (← getEnv).contains nodeName then return mkConst nodeName
  let value ← if stop - start ≤ 16 then pure (buildConj arr start stop) else do
    let mid := start + (stop - start) / 2
    pure <| mkApp2 (mkConst ``Sat.Fmla.and)
      (← namedFormula name arr start mid) (← namedFormula name arr mid stop)
  addDecl <| .defnDecl {
    name := nodeName
    levelParams := []
    type := mkConst ``Sat.Fmla
    value
    hints := .regular 0
    safety := .safe
  }
  return mkConst nodeName

/-- Initial clause proofs through the named formula tree. -/
partial def namedClauses (name : Name) (arr : Array (Array Int)) (ctx : Expr)
    (start stop : Nat) (p : Expr) (db : Std.HashMap Nat Mathlib.Tactic.Sat.Clause) :
    TermElabM (Std.HashMap Nat Mathlib.Tactic.Sat.Clause) := do
  if stop - start ≤ 16 then
    return (buildClauses arr ctx start stop (buildConj arr start stop) p (start, db)).2
  let mid := start + (stop - start) / 2
  let left ← namedFormula name arr start mid
  let right ← namedFormula name arr mid stop
  let lp := mkApp4 (mkConst ``Sat.Fmla.subsumes_left) ctx left right p
  let rp := mkApp4 (mkConst ``Sat.Fmla.subsumes_right) ctx left right p
  let db ← namedClauses name arr ctx start mid lp db
  namedClauses name arr ctx mid stop rp db

/-- Import one segment of a refutation, reusing earlier checked clause theorems. -/
def generateChunk (name : Name) (cnf lrat : String) : TermElabM Unit := do
  let .success _ (_, arr) := Parser.parseDimacs ⟨_, cnf.startPos⟩
    | throwError "Invalid CNF"
  let .success _ steps := Parser.parseLRAT ⟨_, lrat.startPos⟩
    | throwError "Invalid LRAT"
  let ctxName := name ++ `formula
  let ctxValue ← namedFormula name arr 0 arr.size
  unless (← getEnv).contains ctxName do
    addDecl <| .defnDecl {
      name := ctxName
      levelParams := []
      type := mkConst ``Sat.Fmla
      value := ctxValue
      hints := .regular 0
      safety := .safe
    }
  let ctx := mkConst ctxName
  let p := mkApp (mkConst ``Sat.Fmla.subsumes_self) ctx
  let mut db ← namedClauses name arr ctx 0 arr.size p {}
  for step in steps do
    match step with
    | .del ds => db := ds.foldl (·.erase ·) db
    | .add i ns pf =>
      for parent in pf do
        unless db.contains parent.natAbs do
          let parentName := name ++ Name.mkSimple s!"step_{parent.natAbs}"
          let info ← getConstInfo parentName
          let clause := info.type.appArg!
          let lits ← IO.ofExcept (clauseLiterals clause)
          db := db.insert parent.natAbs { lits, expr := clause, proof := mkConst parentName }
      let clause := buildClause ns
      let .ok proof := buildProofStep db ns pf ctx clause
        | throwError "Invalid LRAT step {i}"
      let stepName := name ++ Name.mkSimple s!"step_{i}"
      addDecl <| .thmDecl {
        name := stepName
        levelParams := []
        type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx clause
        value := proof
      }
      db := db.insert i { lits := ns, expr := clause, proof := mkConst stepName }

/-- Split large certificates into modules while preserving ordinary kernel checking. -/
elab "equilateral_certificate_chunk " n:ident ppSpace cnf:term:max
    ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    withOptions (Elab.async.set · false) <| withExporting (isExporting := true) <|
      withEnableInfoTree false <| generateChunk name cnf lrat
  Command.liftCoreM TaxicabEquilateral.documentGeneratedCertificates

end TaxicabEquilateral.Certificate
