module

public import Mathlib.Tactic.Common
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Apply

/-!
# The tactic `prove_def`

`prove_def` proves goals `DP P` and `DT f` of `UltimateL.Basic.SetTheory.Definability`: that a
predicate or a function over a model of set theory is definable. It reads the expression from the
outside in. Connectives, quantifiers and variables are handled by name; any other operation or
predicate by the lemmas tagged `@[defn]` for its head symbol, then by the local hypotheses, and
finally by unfolding its definition.
-/

public meta section

open Lean Meta Elab Tactic

namespace SetModel.ProveDef

/-- Beta reduction at the head, repeated as long as it applies. -/
partial def headBeta' (e : Expr) : Expr :=
  let e' := e.consumeMData.headBeta
  if e' == e then e else headBeta' e'

/-- The goals of the tactic: `(isPredicate, body)` for `DP fun c => body` or `DT fun c => body`. -/
def target? (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  let fn := e.getAppFn
  if fn.isConstOf `SetModel.DP then
    return some (true, (← etaExpand e.appArg!).headBeta)
  else if fn.isConstOf `SetModel.DT then
    return some (false, (← etaExpand e.appArg!).headBeta)
  else return none

/-- The lemmas tagged `@[defn]`, by the head symbol of the expression that they treat. -/
initialize defnExt : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, d) => m.insert k ((m.getD k #[]).push d)
    addImportedFn := fun as => as.foldl (init := {}) fun m a =>
      a.foldl (init := m) fun m (k, d) => m.insert k ((m.getD k #[]).push d) }

initialize registerBuiltinAttribute {
  name := `defn
  descr := "definability lemma used by `prove_def`"
  applicationTime := .afterTypeChecking
  add := fun decl _ _ => do
    let key ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ concl => do
        let some (_, lam) ← target? concl | throwError "not a definability lemma"
        lambdaTelescope lam fun _ body => do
          let some k := (headBeta' body).getAppFn.constName? | throwError "no head symbol"
          return k
    modifyEnv fun env => defnExt.addEntry env (key, decl) }

/-- Rewrites `Fin.init q i` as `q i.castSucc` at the head of `e`. -/
partial def unfoldInit (e : Expr) : Expr :=
  let e := headBeta' e
  if e.isAppOfArity `Fin.init 4 then
    let args := e.getAppArgs
    unfoldInit (mkApp args[2]! (mkApp2 (mkConst `Fin.castSucc) args[0]! args[3]!))
  else e

/-- Applies the lemma `n`, with the goal in the form `kind fun c => body`. -/
def applyConst (g : MVarId) (n : Name) : MetaM (List MVarId) := do
  g.apply (← mkConstWithFreshMVarLevels n) { allowSynthFailures := false }

/-- One step of `prove_def`. -/
def step (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if tgt.isForall then return [(← g.intro1).2]
  let some (isP, lam) ← target? tgt | throwError "prove_def: unexpected goal{indentExpr tgt}"
  let .lam x dom body bi := lam | throwError "prove_def: unexpected goal{indentExpr tgt}"
  let mk (b : Expr) : Expr := .lam x dom b bi
  let body := headBeta' body
  if !body.hasLooseBVars then
    return ← applyConst g (if isP then `SetModel.DP.const else `SetModel.DT.const)
  let g ← g.replaceTargetDefEq (mkApp tgt.appFn! (mk body))
  -- apply a lemma with its explicit predicates given
  let withArgs (n : Name) (as : List (Name × Expr)) : MetaM (List MVarId) := do
    let c ← mkConstWithFreshMVarLevels n
    let (ms, _, _) ← forallMetaTelescopeReducing (← inferType c)
    for (a, e) in as do
      for m in ms do
        if (← m.mvarId!.getDecl).userName == a then
          unless ← isDefEq m e do throwError "prove_def: {n} does not apply"
    g.apply (mkAppN c ms) { allowSynthFailures := false }
  if isP then
    match body with
    | .forallE y A B _ =>
      if ← lambdaTelescope (mk A) fun _ A => isProp A then
        return ← withArgs `SetModel.DP.imp [(`P, mk A), (`Q, mk (B.lowerLooseBVars 1 1))]
      else
        return ← withArgs `SetModel.DP.all [(`P, mk (.lam y A B .default))]
    | _ =>
    match body.getAppFnArgs with
    | (``Exists, #[_, p]) =>
      return ← withArgs `SetModel.DP.ex [(`P, mk p)]
    | (``And, #[p, q]) => return ← withArgs `SetModel.DP.and [(`P, mk p), (`Q, mk q)]
    | (``Or, #[p, q]) => return ← withArgs `SetModel.DP.or [(`P, mk p), (`Q, mk q)]
    | (``Iff, #[p, q]) => return ← withArgs `SetModel.DP.iff [(`P, mk p), (`Q, mk q)]
    | (``Not, #[p]) => return ← withArgs `SetModel.DP.not [(`P, mk p)]
    | (``Eq, #[_, a, b]) => return ← withArgs `SetModel.DP.eq [(`f, mk a), (`g, mk b)]
    | (``Ne, #[_, a, b]) => return ← withArgs `SetModel.DP.ne [(`f, mk a), (`g, mk b)]
    | _ => pure ()
  else
    let body' := unfoldInit body
    if let .app (.bvar 0) i := body' then
      unless i.hasLooseBVars do
        let g ← g.replaceTargetDefEq (mkApp tgt.appFn! (mk body'))
        return ← applyConst g `SetModel.DT.var
  let fn := body.getAppFn
  if let some k := fn.constName? then
    for r in ((defnExt.getState (← getEnv)).getD k #[]).reverse do
      if let some gs ← observing? (withTransparency .instances (applyConst g r)) then return gs
  let hyps ← (← getLCtx).foldlM (init := #[]) fun hs d => do
    if d.isImplementationDetail then return hs
    let (_, _, concl) ← forallMetaTelescope (← instantiateMVars d.type)
    match ← target? concl with
    | some (b, .lam _ _ body' _) =>
      if b == isP && (headBeta' body').getAppFn == fn then return hs.push d.toExpr else return hs
    | _ => return hs
  for h in hyps do
    if let some gs ← observing? (withTransparency .instances (g.apply h)) then return gs
  -- a local definition
  if let .fvar id := fn then
    if let some v ← id.getValue? then
      let body' := headBeta' (mkAppN v body.getAppArgs)
      return [← g.replaceTargetDefEq (mkApp tgt.appFn! (mk body'))]
  -- an expression in all variables but the last one
  let weaken? ← lambdaTelescope (mk body) fun xs b => do
    let c := xs[0]!
    let some ic := b.find? fun e => e.isAppOfArity `Fin.init 3 && e.appArg! == c | return none
    let b' ← kabstract b ic
    if b'.containsFVar c.fvarId! then return none
    let ty ← Core.betaReduce (← inferType ic)
    return some (Expr.lam x ty b' bi)
  if let some f := weaken? then
    if fn.isFVar then
      return ← withArgs (if isP then `SetModel.DP.init else `SetModel.DT.comp_init)
        [(if isP then `P else `f, f)]
  if let some body' ← lambdaTelescope (mk body) fun xs b => do
      match ← delta? b with
      | some b' => return some (← mkLambdaFVars xs (headBeta' b'))
      | none => return none
  then
    return [← g.replaceTargetDefEq (mkApp tgt.appFn! body')]
  throwError "prove_def: no rule for{indentExpr tgt}"

/-- Proves that a predicate or a function over a model of set theory is definable. -/
elab "prove_def" : tactic => do
  let mut goals := [← getMainGoal]
  let mut fuel := 5000
  while !goals.isEmpty do
    if fuel == 0 then throwError "prove_def: too many steps"
    fuel := fuel - 1
    match goals with
    | [] => pure ()
    | g :: gs =>
      if ← g.isAssigned then goals := gs
      else if ← g.withContext g.assumptionCore then goals := gs
      else goals := (← step g) ++ gs
  replaceMainGoal []

end SetModel.ProveDef
