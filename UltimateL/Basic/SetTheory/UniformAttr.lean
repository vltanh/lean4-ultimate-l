module

public meta import UltimateL.Basic.SetTheory.DefnAttr
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Tactic.Apply

/-!
# The tactic `prove_up`

`prove_up` proves goals `UP P` and `UT f` of `UltimateL.Basic.SetTheory.Uniform`: that one formula defines a
predicate or a function in all models of ZFC. It works as `prove_def` does, with the lemmas tagged `@[defnu]`.
-/

public meta section

open Lean Meta Elab Tactic

namespace SetModel.ProveDef

/-- The goals of `prove_up`: `(isPredicate, fun A c => body)` for `UP fun A c => body` or `UT fun A c => body`. -/
def target3? (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  let fn := e.getAppFn
  let isP := fn.isConstOf `SetModel.UP
  if isP || fn.isConstOf `SetModel.UT then
    return some (isP, (← etaExpand e.appArg!).headBeta)
  else return none

/-- The lemmas tagged `@[defnu]`, by the head symbol of the expression that they treat. -/
initialize defnuExt : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, d) => m.insert k ((m.getD k #[]).push d)
    addImportedFn := fun as => as.foldl (init := {}) fun m a =>
      a.foldl (init := m) fun m (k, d) => m.insert k ((m.getD k #[]).push d) }

initialize registerBuiltinAttribute {
  name := `defnu
  descr := "lemma used by `prove_up`"
  applicationTime := .afterTypeChecking
  add := fun decl _ _ => do
    let key ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ concl => do
        let some (_, lam) ← target3? concl | throwError "not a lemma for `prove_up`"
        lambdaTelescope lam fun _ body => do
          let some k := (headBeta' body).getAppFn.constName? | throwError "no head symbol"
          return k
    modifyEnv fun env => defnuExt.addEntry env (key, decl) }

/-- The function `f` with `fun A c => body = fun A c => f A (Fin.init c)`, if there is one. -/
def weaken3? (lam : Expr) : MetaM (Option Expr) :=
  lambdaTelescope lam fun xs b => do
    let c := xs[1]!
    let some ic := b.find? fun e => e.isAppOfArity `Fin.init 3 && e.appArg! == c | return none
    let b' ← kabstract b ic
    if b'.containsFVar c.fvarId! then return none
    let ty ← Core.betaReduce (← inferType ic)
    return some (← mkLambdaFVars #[xs[0]!] (.lam `c ty b' .default))

/-- One step of `prove_up`. -/
def stepU (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if tgt.isForall then return [(← g.intro1).2]
  let some (isP, lam) ← target3? tgt | throwError "prove_up: unexpected goal{indentExpr tgt}"
  let .lam a domA (.lam x dom body bi) bi' := lam | throwError "prove_up: unexpected goal{indentExpr tgt}"
  let mk (b : Expr) : Expr := .lam a domA (.lam x dom b bi) bi'
  let body := headBeta' body
  let g ← g.replaceTargetDefEq (mkApp tgt.appFn! (mk body))
  let withArgs (n : Name) (as : List (Name × Expr)) : MetaM (List MVarId) := do
    let c ← mkConstWithFreshMVarLevels n
    let (ms, _, _) ← forallMetaTelescopeReducing (← inferType c)
    for (a, e) in as do
      for m in ms do
        if (← m.mvarId!.getDecl).userName == a then
          unless ← isDefEq m e do throwError "prove_up: {n} does not apply"
    g.apply (mkAppN c ms) { allowSynthFailures := false }
  if isP then
    match body with
    | .forallE y A B _ =>
      if ← lambdaTelescope (mk A) fun _ A => isProp A then
        return ← withArgs `SetModel.UP.imp [(`P, mk A), (`Q, mk (B.lowerLooseBVars 1 1))]
      else
        return ← withArgs `SetModel.UP.all [(`P, mk (.lam y A B .default))]
    | _ =>
    match body.getAppFnArgs with
    | (``Exists, #[_, p]) => return ← withArgs `SetModel.UP.ex [(`P, mk p)]
    | (``And, #[p, q]) => return ← withArgs `SetModel.UP.and [(`P, mk p), (`Q, mk q)]
    | (``Or, #[p, q]) => return ← withArgs `SetModel.UP.or [(`P, mk p), (`Q, mk q)]
    | (``Iff, #[p, q]) => return ← withArgs `SetModel.UP.iff [(`P, mk p), (`Q, mk q)]
    | (``Not, #[p]) => return ← withArgs `SetModel.UP.not [(`P, mk p)]
    | (``Eq, #[_, a, b]) => return ← withArgs `SetModel.UP.eq [(`f, mk a), (`g, mk b)]
    | (``Ne, #[_, a, b]) => return ← withArgs `SetModel.UP.ne [(`f, mk a), (`g, mk b)]
    | (``True, #[]) => return ← applyConst g `SetModel.UP.true
    | (``False, #[]) => return ← applyConst g `SetModel.UP.false
    | _ => pure ()
  else
    if let .app (.bvar 0) i := unfoldInit body then
      unless i.hasLooseBVars do
        return ← applyConst (← g.replaceTargetDefEq (mkApp tgt.appFn! (mk (unfoldInit body)))) `SetModel.UT.var
  let fn := body.getAppFn
  if let some k := fn.constName? then
    for r in ((defnuExt.getState (← getEnv)).getD k #[]).reverse do
      if let some gs ← observing? (withTransparency .instances (applyConst g r)) then return gs
  if fn.isFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let (_, _, concl) ← forallMetaTelescope (← instantiateMVars d.type)
      let some (_, .lam _ _ (.lam _ _ b _) _) ← target3? concl | continue
      if (headBeta' b).getAppFn == fn then
        if let some gs ← observing? (withTransparency .instances (g.apply d.toExpr)) then return gs
    if let some f ← weaken3? (mk body) then
      return ← if isP then withArgs `SetModel.UP.init [(`P, f)] else withArgs `SetModel.UT.comp_init [(`f, f)]
  let e' ← lambdaTelescope (mk body) fun xs b => do
    match ← delta? b with
    | some b' => return some (← mkLambdaFVars xs (headBeta' b'))
    | none => return none
  if let some e' := e' then return [← g.replaceTargetDefEq (mkApp tgt.appFn! e')]
  throwError "prove_up: no rule for{indentExpr tgt}"

/-- Proves that one formula defines a predicate or a function in all models of ZFC. -/
elab "prove_up" : tactic => do
  let mut goals := [← getMainGoal]
  let mut fuel := 20000
  while !goals.isEmpty do
    if fuel == 0 then throwError "prove_up: too many steps"
    fuel := fuel - 1
    match goals with
    | [] => pure ()
    | g :: gs =>
      if ← g.isAssigned then goals := gs
      else if ← g.withContext g.assumptionCore then goals := gs
      else goals := (← stepU g) ++ gs
  replaceMainGoal []

end SetModel.ProveDef
