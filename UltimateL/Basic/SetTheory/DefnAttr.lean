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

/-! ### The tactic `prove_same` -/

/-- The goals of `prove_same`: `(isPredicate, body, body')` for `DP2 (fun c => body) fun c => body'` or
`DT2 (fun c => body) fun c => body'`. -/
def target2? (e : Expr) : MetaM (Option (Bool × Expr × Expr)) := do
  let e := (← instantiateMVars e).consumeMData
  let fn := e.getAppFn
  let isP := fn.isConstOf `SetModel.DP2
  if isP || fn.isConstOf `SetModel.DT2 then
    let as := e.getAppArgs
    let a ← etaExpand as[as.size - 2]!
    let b ← etaExpand as[as.size - 1]!
    return some (isP, a.headBeta, b.headBeta)
  else return none

/-- The lemmas tagged `@[defn2]`, by the head symbol of the expression that they treat. -/
initialize defn2Ext : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, d) => m.insert k ((m.getD k #[]).push d)
    addImportedFn := fun as => as.foldl (init := {}) fun m a =>
      a.foldl (init := m) fun m (k, d) => m.insert k ((m.getD k #[]).push d) }

initialize registerBuiltinAttribute {
  name := `defn2
  descr := "lemma used by `prove_same`"
  applicationTime := .afterTypeChecking
  add := fun decl _ _ => do
    let key ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ concl => do
        let some (_, lam, _) ← target2? concl | throwError "not a lemma for `prove_same`"
        lambdaTelescope lam fun _ body => do
          let some k := (headBeta' body).getAppFn.constName? | throwError "no head symbol"
          return k
    modifyEnv fun env => defn2Ext.addEntry env (key, decl) }

/-- The function `f` with `fun c => body = fun c => f (Fin.init c)`, if there is one. -/
def weaken? (lam : Expr) : MetaM (Option Expr) :=
  lambdaTelescope lam fun xs b => do
    let c := xs[0]!
    let some ic := b.find? fun e => e.isAppOfArity `Fin.init 3 && e.appArg! == c | return none
    let b' ← kabstract b ic
    if b'.containsFVar c.fvarId! then return none
    let ty ← Core.betaReduce (← inferType ic)
    return some (.lam `c ty b' .default)

/-- One step of `prove_same`. -/
def step2 (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  if tgt.isForall then return [(← g.intro1).2]
  let some (isP, lam, lam') ← target2? tgt | throwError "prove_same: unexpected goal{indentExpr tgt}"
  let .lam x dom body bi := lam | throwError "prove_same: unexpected goal{indentExpr tgt}"
  let .lam x' dom' body' bi' := lam' | throwError "prove_same: unexpected goal{indentExpr tgt}"
  let mk (b : Expr) : Expr := .lam x dom b bi
  let mk' (b : Expr) : Expr := .lam x' dom' b bi'
  let body := headBeta' body
  let body' := headBeta' body'
  let setGoal (g : MVarId) (b b' : Expr) : MetaM MVarId :=
    g.replaceTargetDefEq (mkApp (mkApp tgt.appFn!.appFn! (mk b)) (mk' b'))
  let g ← setGoal g body body'
  let withArgs (n : Name) (as : List (Name × Expr)) : MetaM (List MVarId) := do
    let c ← mkConstWithFreshMVarLevels n
    let (ms, _, _) ← forallMetaTelescopeReducing (← inferType c)
    for (a, e) in as do
      for m in ms do
        if (← m.mvarId!.getDecl).userName == a then
          unless ← isDefEq m e do throwError "prove_same: {n} does not apply"
    g.apply (mkAppN c ms) { allowSynthFailures := false }
  let two (n : Name) (l : List (Name × Name × Expr × Expr)) : MetaM (List MVarId) :=
    withArgs n (l.flatMap fun (a, a', e, e') => [(a, mk e), (a', mk' e')])
  if isP then
    match body, body' with
    | .forallE y A B _, .forallE y' A' B' _ =>
      if ← lambdaTelescope (mk A) fun _ A => isProp A then
        return ← two `SetModel.DP2.imp
          [(`P, `P', A, A'), (`Q, `Q', B.lowerLooseBVars 1 1, B'.lowerLooseBVars 1 1)]
      else
        return ← two `SetModel.DP2.all [(`P, `P', .lam y A B .default, .lam y' A' B' .default)]
    | _, _ =>
    match body.getAppFnArgs, body'.getAppFnArgs with
    | (``Exists, #[_, p]), (``Exists, #[_, p']) => return ← two `SetModel.DP2.ex [(`P, `P', p, p')]
    | (``And, #[p, q]), (``And, #[p', q']) =>
      return ← two `SetModel.DP2.and [(`P, `P', p, p'), (`Q, `Q', q, q')]
    | (``Or, #[p, q]), (``Or, #[p', q']) =>
      return ← two `SetModel.DP2.or [(`P, `P', p, p'), (`Q, `Q', q, q')]
    | (``Iff, #[p, q]), (``Iff, #[p', q']) =>
      return ← two `SetModel.DP2.iff [(`P, `P', p, p'), (`Q, `Q', q, q')]
    | (``Not, #[p]), (``Not, #[p']) => return ← two `SetModel.DP2.not [(`P, `P', p, p')]
    | (``Eq, #[_, a, b]), (``Eq, #[_, a', b']) =>
      return ← two `SetModel.DP2.eq [(`f, `f', a, a'), (`g, `g', b, b')]
    | (``Ne, #[_, a, b]), (``Ne, #[_, a', b']) =>
      return ← two `SetModel.DP2.ne [(`f, `f', a, a'), (`g, `g', b, b')]
    | (``True, #[]), (``True, #[]) => return ← applyConst g `SetModel.DP2.true
    | (``False, #[]), (``False, #[]) => return ← applyConst g `SetModel.DP2.false
    | _, _ => pure ()
  else
    if let .app (.bvar 0) i := unfoldInit body then
      unless i.hasLooseBVars do
        return ← applyConst (← setGoal g (unfoldInit body) (unfoldInit body')) `SetModel.DT2.var
  let fn := body.getAppFn
  if let some k := fn.constName? then
    for r in ((defn2Ext.getState (← getEnv)).getD k #[]).reverse do
      if let some gs ← observing? (withTransparency .instances (applyConst g r)) then return gs
  if fn.isFVar then
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let (_, _, concl) ← forallMetaTelescope (← instantiateMVars d.type)
      let some (_, .lam _ _ b _, _) ← target2? concl | continue
      if (headBeta' b).getAppFn == fn then
        if let some gs ← observing? (withTransparency .instances (g.apply d.toExpr)) then return gs
    if let (some f, some f') := (← weaken? (mk body), ← weaken? (mk' body')) then
      return ← if isP then withArgs `SetModel.DP2.init [(`P, f), (`P', f')]
        else withArgs `SetModel.DT2.comp_init [(`f, f), (`f', f')]
  let unfold (e : Expr) : MetaM (Option Expr) := lambdaTelescope e fun xs b => do
    match ← delta? b with
    | some b' => return some (← mkLambdaFVars xs (headBeta' b'))
    | none => return none
  if let (some e, some e') := (← unfold (mk body), ← unfold (mk' body')) then
    return [← g.replaceTargetDefEq (mkApp (mkApp tgt.appFn!.appFn! e) e')]
  throwError "prove_same: no rule for{indentExpr tgt}"

/-- Proves that two predicates or functions, over two models of set theory, are defined by the same
formula without parameters. -/
elab "prove_same" : tactic => do
  let mut goals := [← getMainGoal]
  let mut fuel := 20000
  while !goals.isEmpty do
    if fuel == 0 then throwError "prove_same: too many steps"
    fuel := fuel - 1
    match goals with
    | [] => pure ()
    | g :: gs =>
      if ← g.isAssigned then goals := gs
      else if ← g.withContext g.assumptionCore then goals := gs
      else goals := (← step2 g) ++ gs
  replaceMainGoal []

/-! ### The tactic `prove_sk` -/

/-- The lemmas tagged `@[defn3]`, by the head symbol of the expression that they treat. -/
initialize defn3Ext : SimplePersistentEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (k, d) => m.insert k ((m.getD k #[]).push d)
    addImportedFn := fun as => as.foldl (init := {}) fun m a =>
      a.foldl (init := m) fun m (k, d) => m.insert k ((m.getD k #[]).push d) }

initialize registerBuiltinAttribute {
  name := `defn3
  descr := "lemma used by `prove_sk`"
  applicationTime := .afterTypeChecking
  add := fun decl _ _ => do
    let key ← MetaM.run' do
      forallTelescope (← getConstInfo decl).type fun _ concl => do
        unless concl.isAppOf `SetModel.SkP || concl.isAppOf `SetModel.SkF do
          throwError "not a lemma for `prove_sk`"
        lambdaTelescope (← etaExpand concl.appArg!).headBeta fun _ body => do
          let some k := (headBeta' body).getAppFn.constName? | throwError "no head symbol"
          return k
    modifyEnv fun env => defn3Ext.addEntry env (key, decl) }

/-- One step of `prove_sk`. -/
def step3 (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let tgt := (← instantiateMVars (← g.getType)).consumeMData
  let isP := tgt.isAppOf `SetModel.SkP
  unless isP || tgt.isAppOf `SetModel.SkF do throwError "prove_sk: unexpected goal{indentExpr tgt}"
  let .lam x dom body bi := (← etaExpand tgt.appArg!).headBeta |
    throwError "prove_sk: unexpected goal{indentExpr tgt}"
  let mk (b : Expr) : Expr := .lam x dom b bi
  let body := headBeta' body
  let g ← g.replaceTargetDefEq (mkApp tgt.appFn! (mk body))
  let withArgs (n : Name) (as : List (Name × Expr)) : MetaM (List MVarId) := do
    let c ← mkConstWithFreshMVarLevels n
    let (ms, _, _) ← forallMetaTelescopeReducing (← inferType c)
    for (a, e) in as do
      for m in ms do
        if (← m.mvarId!.getDecl).userName == a then
          unless ← isDefEq m e do throwError "prove_sk: {n} does not apply"
    g.apply (mkAppN c ms) { allowSynthFailures := false }
  -- the matrix of a quantifier bounded by the algebra
  let quant (n : Name) (y : Name) (A b : Expr) : MetaM (List MVarId) :=
    withArgs n [(`P, mk (.lam y A b .default))]
  if isP then
    match body with
    | .forallE y A B _ =>
      if ← lambdaTelescope (mk A) fun _ A => isProp A then
        return ← withArgs `SetModel.SkP.imp [(`P, mk A), (`Q, mk (B.lowerLooseBVars 1 1))]
      else if let .forallE _ _ C _ := B then
        return ← quant `SetModel.SkP.all y A (C.lowerLooseBVars 1 1)
    | _ =>
    match body.getAppFnArgs with
    | (``Exists, #[A, .lam y _ b _]) =>
      if let (``And, #[_, q]) := b.getAppFnArgs then return ← quant `SetModel.SkP.ex y A q
    | (``And, #[p, q]) => return ← withArgs `SetModel.SkP.and [(`P, mk p), (`Q, mk q)]
    | (``Or, #[p, q]) => return ← withArgs `SetModel.SkP.or [(`P, mk p), (`Q, mk q)]
    | (``Iff, #[p, q]) => return ← withArgs `SetModel.SkP.iff [(`P, mk p), (`Q, mk q)]
    | (``Not, #[p]) => return ← withArgs `SetModel.SkP.not [(`P, mk p)]
    | (``Eq, #[_, a, b]) => return ← withArgs `SetModel.SkP.eq [(`F, mk a), (`G, mk b)]
    | (``Membership.mem, #[_, _, _, b, a]) =>
      return ← withArgs `SetModel.SkP.mem [(`F, mk a), (`G, mk b)]
    | _ => pure ()
  else
    match body.getAppFnArgs with
    | (`SetModel.opair, as) =>
      return ← withArgs `SetModel.SkF.pair [(`F, mk as[as.size - 2]!), (`G, mk as[as.size - 1]!)]
    | (`SetModel.pfst, as) => return ← withArgs `SetModel.SkF.fst [(`F, mk as.back!)]
    | (`SetModel.psnd, as) => return ← withArgs `SetModel.SkF.snd [(`F, mk as.back!)]
    | (`SetModel.app, as) =>
      if !as[as.size - 2]!.hasLooseBVars then
        if let some gs ← observing? (withArgs `SetModel.SkF.app
          [(`f, as[as.size - 2]!), (`G, mk as.back!)]) then return gs
    | _ => pure ()
    if body == .bvar 0 then return ← applyConst g `SetModel.SkF.id
    if let some gs ← observing? (applyConst g `SetModel.SkF.const) then return gs
  -- a hypothesis on a local operation or predicate, or a proved one
  let comp : MetaM (List MVarId) := do
    if body.isApp && body.appArg! != .bvar 0 && !body.appFn!.hasLooseBVars then
      if isP then withArgs `SetModel.SkP.comp [(`P, body.appFn!), (`G, mk body.appArg!)]
      else withArgs `SetModel.SkF.comp [(`F, body.appFn!), (`G, mk body.appArg!)]
    else throwError "prove_sk: no rule for{indentExpr tgt}"
  let defn := body.getAppFn.constName?
  if let some k := defn then
    for r in ((defn3Ext.getState (← getEnv)).getD k #[]).reverse do
      if let some gs ← observing? (withTransparency .instances (applyConst g r)) then return gs
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some gs ← observing? (withTransparency .instances (g.apply d.toExpr)) then return gs
  comp

/-- Proves that a predicate or an operation on the algebra of a hypothesis `hB : IsAlg B g c` is given by
a Skolem function. -/
elab "prove_sk" : tactic => do
  let mut goals := [← getMainGoal]
  let mut fuel := 20000
  while !goals.isEmpty do
    if fuel == 0 then throwError "prove_sk: too many steps"
    fuel := fuel - 1
    match goals with
    | [] => pure ()
    | g :: gs =>
      if ← g.isAssigned then goals := gs
      else if ← g.withContext g.assumptionCore then goals := gs
      else goals := (← step3 g) ++ gs
  replaceMainGoal []

end SetModel.ProveDef
