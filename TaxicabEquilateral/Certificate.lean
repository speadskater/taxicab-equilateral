/-
Copyright (c) 2026 Josh Fitzhugh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Fitzhugh
-/
module

public import TaxicabEquilateral.FourPoint
public import TaxicabEquilateral.SatCertificate
public import Mathlib.Tactic.ITauto

/-!
# Reconstructing finite order certificates

The external SAT solver and certificate generator are untrusted. Every input
clause is proved from `OrderConditions`, and every LRAT step is reconstructed
as an ordinary proof term by mathlib. No compiled decision axiom is used.
-/

@[expose] public section

namespace TaxicabEquilateral

theorem satisfies_one {v : Sat.Valuation} {c : Sat.Clause} (h : v.satisfies c) :
    v.satisfies_fmla (Sat.Fmla.one c) :=
  ⟨fun e he => by
    have heq : e = c := List.mem_singleton.mp he
    subst e
    exact h⟩

theorem satisfies_and {v : Sat.Valuation} {a b : Sat.Fmla}
    (ha : v.satisfies_fmla a) (hb : v.satisfies_fmla b) :
    v.satisfies_fmla (a.and b) :=
  ⟨fun c hc => (List.mem_append.mp hc).elim (ha.prop c) (hb.prop c)⟩

end TaxicabEquilateral

public meta section

namespace TaxicabEquilateral.Certificate

open Lean Meta Elab Mathlib.Tactic.Sat
open Lean.Elab.Term (TermElabM evalTerm)

/-- Read an array from untrusted certificate metadata. -/
def jsonArray (j : Json) : TermElabM (Array Json) :=
  IO.ofExcept j.getArr?

/-- Read a natural number from untrusted certificate metadata. -/
def jsonNat (j : Json) : TermElabM Nat := IO.ofExcept j.getNat?

/-- Require a named metadata field. -/
def field (j : Json) (s : String) : TermElabM Json := IO.ofExcept (j.getObjVal? s)

/-- Construct a finite index together with a kernel-checkable bounds proof. -/
def finLiteral (n i : Nat) : MetaM Expr := do
  mkAppM ``Fin.mk #[toExpr i, ← mkDecideProof (← mkAppM ``LT.lt #[toExpr i, toExpr n])]

/-- Interpret an AND gate as a proposition. -/
def conjunction (xs : Array Expr) : Expr :=
  if xs.size = 1 then xs[0]! else
    xs.toList.foldr (fun a b => mkApp2 (mkConst ``And) a b) (mkConst ``True)

/-- Interpret an OR gate as a proposition. -/
def disjunction (xs : Array Expr) : Expr :=
  xs.toList.foldr (fun a b => mkApp2 (mkConst ``Or) a b) (mkConst ``False)

/-- Reconstruct a clause proof from propositional logic and an optional geometric fact. -/
def proveClause (ty : Expr) (fact? : Option Expr) : TermElabM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar ty
  let mut goal := g.mvarId!
  if let some fact := fact? then
    let (_, g') ← (← goal.assert `certificateFact (← inferType fact) fact).intro1P
    goal := g'
  let goals ← Tactic.run goal do
    if fact?.isSome then
      Tactic.evalTactic (← `(tactic|
        ((try simp only [Star, Pair, Fin.exists_fin_succ, Fin.exists_fin_zero,
            or_false, and_true, and_assoc, or_assoc] at *);
          itauto)))
    else
      Tactic.evalTactic (← `(tactic| itauto))
  unless goals.isEmpty do throwError "Unproved certificate clause"
  instantiateMVars g

/-- Prove a gate clause with abstract inputs before instantiating its larger formulas. -/
def gateTemplate (op : String) (arity : Nat) (shape : Array Int) : TermElabM Expr := do
  let fields := (List.range arity).toArray.map fun i =>
    (Name.mkSimple s!"p{i}", mkSort .zero)
  withLocalDeclsDND fields fun ps => do
    let q := if op == "and" then conjunction ps else disjunction ps
    let ty := shape.toList.foldr (fun lit rest =>
      let p := if lit.natAbs = arity + 1 then q else ps[lit.natAbs - 1]!
      mkForall .anonymous .default (if lit > 0 then mkApp (mkConst ``Not) p else p) rest)
      (mkConst ``False)
    mkLambdaFVars ps (← proveClause ty none)

/-- Select the proved order condition named by an input clause's metadata. -/
def inputFact (reason : Json) (R h : Expr) (assumptions : Array Expr)
    (d m : Nat) : TermElabM (Option Expr) := do
  let a ← jsonArray reason
  let tag ← IO.ofExcept a[0]!.getStr?
  let point (j : Json) := do finLiteral m (← jsonNat j)
  let coord (j : Json) := do finLiteral d (← jsonNat j)
  match tag with
  | "gate" => return none
  | "assumption" => return some assumptions[← jsonNat a[1]!]!
  | "sorted" =>
    let i ← point a[1]!
    let j ← point a[2]!
    let hij ← mkDecideProof (← mkAppM ``LT.lt #[i, j])
    return some (← mkAppM ``OrderConditions.sorted #[h, i, j, hij])
  | "asymm" => return some (← mkAppM ``OrderConditions.asymm
      #[h, ← coord a[1]!, ← point a[2]!, ← point a[3]!])
  | "trans" => return some (← mkAppM ``OrderConditions.trans
      #[h, ← coord a[1]!, ← point a[2]!, ← point a[3]!, ← point a[4]!])
  | "negTrans" => return some (← mkAppM ``OrderConditions.negTrans
      #[h, ← coord a[1]!, ← point a[2]!, ← point a[3]!, ← point a[4]!])
  | "distinct" =>
    let i ← point a[1]!
    let j ← point a[2]!
    let hij ← mkDecideProof (mkApp (mkConst ``Not) (← mkEq i j))
    return some (← mkAppM ``OrderConditions.distinct #[h, i, j, hij])
  | "star" | "pair" =>
    let q ← (← jsonArray a[1]!).mapM point
    let hab ← mkDecideProof (← mkAppM ``LT.lt #[q[0]!, q[1]!])
    let hbc ← mkDecideProof (← mkAppM ``LT.lt #[q[1]!, q[2]!])
    let hce ← mkDecideProof (← mkAppM ``LT.lt #[q[2]!, q[3]!])
    let name := if tag == "star" then ``OrderConditions.star else ``OrderConditions.pair
    let fact ← mkAppM name #[h, q[0]!, q[1]!, q[2]!, q[3]!, hab, hbc, hce]
    let pos ← jsonNat a[2]!
    return some (← match pos, tag with
      | 1, _ => mkAppM ``And.left #[fact]
      | 2, "star" => mkAppM ``And.left #[← mkAppM ``And.right #[fact]]
      | _, _ => mkAppM ``And.right #[fact] >>= fun p =>
          if tag == "star" then mkAppM ``And.right #[p] else pure p)
  | _ => throwError "Unknown certificate input {tag} for {R}"

/-- Assemble checked input clauses into satisfaction of the complete CNF. -/
partial def satisfiesTree (v f : Expr) (proofs : Array Expr)
    (start stop : Nat) : MetaM Expr := do
  if stop - start == 1 then
    return mkApp3 (mkConst ``satisfies_one) v f.appArg! proofs[start]!
  let mid := start + (stop - start) / 2
  let f₁ := f.appFn!.appArg!
  let f₂ := f.appArg!
  return mkApp5 (mkConst ``satisfies_and) v f₁ f₂ (← satisfiesTree v f₁ proofs start mid)
    (← satisfiesTree v f₂ proofs mid stop)

/-- A balanced family of named lookups avoids linear kernel array reductions. -/
partial def valuationTree (name : Name) (R : Expr) (props : Array Expr)
    (start stop : Nat) : TermElabM Expr := withNewMCtxDepth do
  let body ← withLocalDeclD `_i (mkConst ``Nat) fun i => do
    let body ← if stop - start == 1 then pure props[start]! else do
      let mid := start + (stop - start) / 2
      let left ← valuationTree name R props start mid
      let right ← valuationTree name R props mid stop
      let cond ← mkAppM ``LT.lt #[i, toExpr mid]
      mkAppM ``ite #[cond, mkApp left i, mkApp right i]
    mkLambdaFVars #[R, i] body
  let fnName := name ++ Name.mkSimple s!"valuation_{start}_{stop}"
  let body ← instantiateMVars body
  addDecl <| .defnDecl {
    name := fnName
    levelParams := []
    type := ← inferType body
    value := body
    hints := .regular 0
    safety := .safe
  }
  resetCache
  return mkApp (mkConst fnName) R

/-- Reconstruct a small certificate directly as named kernel-checked theorems. -/
def checkedRefutation (arr : Array (Array Int)) (steps : Array LRATStep)
    (name : Name) : TermElabM (Expr × Expr × Expr) := do
  let ctxValue := buildConj arr 0 arr.size
  let ctxName := name ++ `formula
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
  let mut db := (buildClauses arr ctx 0 arr.size ctxValue p default).2
  for step in steps do
    match step with
    | .del ds => db := ds.foldl (·.erase ·) db
    | .add i ns pf =>
      let clause := buildClause ns
      let .ok proof := buildProofStep db ns pf ctx clause
        | throwError "Invalid LRAT step {i}"
      -- Named intermediate theorems keep kernel checking within the RAM limit.
      let stepName := name ++ Name.mkSimple s!"step_{i}"
      addDecl <| .thmDecl {
        name := stepName
        levelParams := []
        type := mkApp2 (mkConst ``Sat.Fmla.proof) ctx clause
        value := proof
      }
      if ns.isEmpty then return (ctx, ctxValue, mkConst stepName)
      db := db.insert i { lits := ns, expr := clause, proof := mkConst stepName }
  throwError "The certificate does not derive the empty clause"

/-- Reconstruct the geometric input clauses and the LRAT proof without new axioms. -/
def generate (name : Name) (metadata cnf lrat : String) : TermElabM Unit := do
  IO.println "Parsing certificate inputs"
  (← IO.getStdout).flush
  let info ← IO.ofExcept (Json.parse metadata)
  let d ← jsonNat (← field info "d")
  let m ← jsonNat (← field info "n")
  unless 0 < d do throwError "A positive dimension is required"
  let atoms ← field info "atoms"
  let gates ← field info "gates"
  let reasons ← jsonArray (← field info "reasons")
  let .success _ (nvars, clauses) := Parser.parseDimacs ⟨_, cnf.startPos⟩
    | throwError "Invalid CNF input"
  let .success _ steps := Parser.parseLRAT ⟨_, lrat.startPos⟩
    | throwError "Invalid LRAT input"
  unless clauses.size = reasons.size do throwError "Input clause count mismatch"
  IO.println "Constructing the geometric interpretation"
  (← IO.getStdout).flush
  let Rtype := mkApp2 (mkConst ``Comparisons) (toExpr d) (toExpr m)
  let (type, value) ← withLocalDeclD `R Rtype fun R => do
    let htype := mkApp3 (mkConst ``OrderConditions) (toExpr (d - 1)) (toExpr m) R
    withLocalDeclD `h htype fun h => do
      let mut props : Array Expr := #[]
      for id in [1:nvars + 1] do
        let key := toString id
        let prop ← match atoms.getObjVal? key with
          | .ok data => do
            let a ← jsonArray data
            pure <| mkApp3 R (← finLiteral d (← jsonNat a[0]!))
              (← finLiteral m (← jsonNat a[1]!)) (← finLiteral m (← jsonNat a[2]!))
          | .error _ => do
            let gate ← jsonArray (← field gates key)
            let args ← (← jsonArray gate[1]!).mapM fun j => do
              let id ← jsonNat j
              unless 0 < id ∧ id ≤ props.size do throwError "Gate is not topologically ordered"
              pure props[id - 1]!
            let op ← IO.ofExcept gate[0]!.getStr?
            match op with
            | "and" => pure (conjunction args)
            | "or" => pure (disjunction args)
            | _ => throwError "Unknown gate {op}"
        props := props.push prop
      IO.println s!"Constructing lookup for {props.size} propositions"
      (← IO.getStdout).flush
      let v ← valuationTree name R props 0 props.size
      let assumptionData := (info.getObjVal? "assumptions" >>= Json.getArr?).toOption.getD #[]
      let assumptionTypes ← assumptionData.mapIdxM fun i data => do
        let lit ← IO.ofExcept data.getInt?
        let p := props[lit.natAbs - 1]!
        pure (Name.mkSimple s!"case{i}", if lit > 0 then p else mkApp (mkConst ``Not) p)
      withLocalDeclsDND assumptionTypes fun assumptions => do
        IO.println s!"Checking {clauses.size} geometric input clauses"
        (← IO.getStdout).flush
        let mut proofs := #[]
        let mut templates : Std.HashMap String Expr := {}
        for i in [:clauses.size] do
          let ty := clauses[i]!.toList.foldr (fun lit rest =>
            let p := props[lit.natAbs - 1]!
            let p := if lit > 0 then mkApp (mkConst ``Not) p else p
            mkForall .anonymous .default p rest) (mkConst ``False)
          let reason ← jsonArray reasons[i]!
          let proof ← if reason[0]!.getStr? == .ok "gate" then do
            let q ← jsonNat reason[1]!
            let data ← jsonArray (← field gates (toString q))
            let op ← IO.ofExcept data[0]!.getStr?
            let inputs ← (← jsonArray data[1]!).mapM jsonNat
            let shape ← clauses[i]!.mapM fun lit => do
              let id ← if lit.natAbs == q then pure (inputs.size + 1) else
                match inputs.toList.idxOf? lit.natAbs with
                | some j => pure (j + 1)
                | none => throwError "Invalid gate clause"
              pure (if lit > 0 then (id : Int) else -(id : Int))
            let key := s!"{op}:{inputs.size}:{shape}"
            let template ← match templates[key]? with
              | some p => pure p
              | none => do
                let p ← withNewMCtxDepth <| gateTemplate op inputs.size shape
                templates := templates.insert key p
                pure p
            pure (mkAppN template (inputs.map fun id => props[id - 1]!))
          else withNewMCtxDepth do
            proveClause ty (← inputFact reasons[i]! R h assumptions d m)
          proofs := proofs.push proof
          if (i + 1) % 1000 == 0 then
            resetCache
            IO.println s!"Input clauses: {i + 1}"
            (← IO.getStdout).flush
        IO.println "Reconstructing LRAT proof"
        let (_, ctxValue, refutation) ← match info.getObjVal? "refutation" with
          | .ok ref => do
            let refName ← IO.ofExcept ref.getStr?
            let refutation := mkConst refName.toName
            let refType ← inferType refutation
            pure (refType.appFn!.appArg!, buildConj clauses 0 clauses.size, refutation)
          | .error _ => checkedRefutation clauses steps name
        IO.println "Connecting the certificate to the geometry"
        let sat ← satisfiesTree v ctxValue proofs 0 proofs.size
        let result := mkApp2 refutation v sat
        let binders := #[R, h] ++ assumptions
        pure (← mkForallFVars binders (mkConst ``False), ← mkLambdaFVars binders result)
  addDecl <| .thmDecl { name, levelParams := [], type, value }
  IO.println s!"Checked {name}"

/-- Import untrusted finite-order data and reconstruct an ordinary kernel proof. -/
elab "equilateral_certificate " n:ident ppSpace metadata:term:max
    ppSpace cnf:term:max ppSpace lrat:term:max : command => do
  let name := (← getCurrNamespace) ++ n.getId
  Command.liftTermElabM do
    let metadata ← unsafe evalTerm String (mkConst ``String) metadata
    let cnf ← unsafe evalTerm String (mkConst ``String) cnf
    let lrat ← unsafe evalTerm String (mkConst ``String) lrat
    withOptions (Elab.async.set · false) <| withEnableInfoTree false <|
      generate name metadata cnf lrat
  Command.liftCoreM TaxicabEquilateral.documentGeneratedCertificates

end TaxicabEquilateral.Certificate
