module

public import UltimateL.Basic.Forcing.Evaluate
public import UltimateL.Basic.Forcing.Filter
public import UltimateL.Basic.Forcing.Ordinals
public import UltimateL.Basic.SetTheory.ClassStructure

/-!
# The generic extension as the least extension

`IsGen P R G` says that `G` is a `V`-generic filter on the poset `(P, R)`. `IsGenExt G W i` says that `W`, with the embedding
`i : V → W`, is the generic extension `V[G]`: the least transitive model of ZFC that contains `V` and `G`. The extension `G.Ext` built from
names has this property when `V` is a model of ZFC (`Generic.isGenExt`), and every model with the property is isomorphic to it over `V`
(`IsGenExt.exists_equiv`). If `V` is a model of ZF, then `G.Ext` is the least transitive model of ZF that contains `V` and `G`
(`Generic.mem_of_isZF`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Equiv

variable {W U : Type u} [L.Structure W] [L.Structure U]

/-- A bijection that preserves membership is an isomorphism. -/
def equivOfMem (f : W ≃ U) (h : ∀ x y, f x ∈ f y ↔ x ∈ y) : W ≃[L] U where
  toEquiv := f
  map_fun' g := g.elim
  map_rel' := by
    rintro _ ⟨⟩ x
    have h1 := h (x 0) (x 1)
    rw [show x = ![x 0, x 1] from by ext j; fin_cases j <;> rfl,
      show (f.toFun ∘ ![x 0, x 1]) = ![f (x 0), f (x 1)] from by ext j; fin_cases j <;> rfl]
    exact h1

theorem mem_equiv (e : W ≃[L] U) {x y : W} : e x ∈ e y ↔ x ∈ y := by
  have := e.map_rel Rel.mem ![x, y]
  rwa [show (e ∘ ![x, y]) = ![e x, e y] from by ext j; fin_cases j <;> rfl] at this

theorem IsZFC.of_equiv [IsZFC W] (e : W ≃[L] U) : IsZFC U := by
  have : U ⊨ ZFC := (e.toElementaryEmbedding.theory_model_iff ZFC).1 models_ZFC
  infer_instance

theorem IsZF.of_equiv [IsZF W] (e : W ≃[L] U) : IsZF U := by
  have : U ⊨ ZF := (e.toElementaryEmbedding.theory_model_iff ZF).1 models_ZF
  infer_instance

theorem equiv_opair [IsZF W] [IsZF U] (e : W ≃[L] U) (x y : W) : e (opair x y) = opair (e x) (e y) :=
  (EndEmb.mk e (fun _ _ => mem_equiv e) e.injective fun _ u _ => ⟨e.symm u, (e.apply_symm_apply u).symm⟩).map_opair x y

end Equiv

section Defs

variable {V : Type u} [L.Structure V]

/-- `G` is a `V`-generic filter on the set `P` of conditions with the order `R`. -/
structure IsGen [IsZF V] (P R : V) (G : Set V) : Prop where
  subset : ∀ p, p ∈ G → p ∈ P
  up : ∀ p q, p ∈ G → Le P R p q → q ∈ G
  dir : ∀ p q, p ∈ G → q ∈ G → ∃ r, r ∈ G ∧ Le P R r p ∧ Le P R r q
  meets : ∀ D : V, (∀ p, p ∈ P → ∃ d, d ∈ D ∧ Le P R d p) → ∃ d, d ∈ D ∧ d ∈ G

/-- The model `W`, with the embedding `i` of `V`, is the generic extension `V[G]`: `V` is a transitive class of `W`, the image of `G` is a set
`g` of `W`, and `W` is the only transitive class of `W` that contains `V` and `g` and satisfies ZFC. -/
structure IsGenExt [IsZFC V] (G : Set V) (W : Type u) [L.Structure W] (i : V → W) : Prop where
  mem_iff : ∀ x y, i x ∈ i y ↔ x ∈ y
  trans : ∀ x w, w ∈ i x → ∃ y, w = i y
  minimal : ∃ g : W, (∀ w, w ∈ g ↔ ∃ p, p ∈ G ∧ w = i p) ∧
    ∀ N : W → Prop, (∀ x y, N x → y ∈ x → N y) → (∀ x, N (i x)) → N g → IsZFC (classSub N) → ∀ w, N w

end Defs

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

theorem Generic.isGen {ℙ : ForcingNotion V} (G : Generic ℙ) : IsGen ℙ.P ℙ.R G.carrier :=
  ⟨fun _ => G.mem_P, fun _ _ => G.up, fun _ _ => G.dir, G.meets⟩

/-- A generic filter as an object of the type `Generic`. -/
def IsGen.generic {ℙ : ForcingNotion V} {G : Set V} (h : IsGen ℙ.P ℙ.R G) : Generic ℙ :=
  ⟨G, h.subset _, h.up _ _, h.dir _ _, h.meets⟩

@[simp] theorem IsGen.mem_generic {ℙ : ForcingNotion V} {G : Set V} (h : IsGen ℙ.P ℙ.R G) {p : V} : p ∈ h.generic ↔ p ∈ G := Iff.rfl

@[simp] theorem IsGen.generic_carrier {ℙ : ForcingNotion V} {G : Set V} (h : IsGen ℙ.P ℙ.R G) : h.generic.carrier = G := rfl

/-- In the generic extension, the value of a name is computed by the evaluation `ev`. -/
theorem Generic.ev_gen {ℙ : ForcingNotion V} (G : Generic ℙ) (a : V) : ev G.gen (G.chkEmb a) = G.val a := by
  obtain ⟨T, ha, hT⟩ := exists_nclosed ℙ.P a
  -- the function that maps the name `t ∈ T` to its value
  let F : G.Ext := G.val (nm (prod (repl T fun t => opN ℙ.P (chk t) t) ℙ.P))
  have hF : ∀ t y, t ∈ T → (opair (G.val (chk t)) y ∈ F ↔ y = G.val t) := fun t y ht => by
    rw [G.mem_val_full]
    constructor
    · rintro ⟨z, hz, h⟩
      obtain ⟨t', ht', rfl⟩ := (mem_repl (by unfold opN upN; prove_def)).1 hz
      rw [G.val_opN, opair_inj, G.val_chk_inj] at h
      rw [h.2, h.1]
    · rintro rfl
      exact ⟨_, (mem_repl (by unfold opN upN; prove_def)).2 ⟨t, ht, rfl⟩, (G.val_opN _ _).symm⟩
  have key : ∀ u : G.Ext, ∀ t, t ∈ G.chkEmb T → opair t u ∈ F → ev G.gen t = u := by
    refine mem_induction (by prove_def) fun u ih t' ht' hu => ?_
    obtain ⟨t, ht, rfl⟩ := G.chkEmb.mem_map.1 ht'
    obtain rfl := (hF t u ht).1 hu
    refine SetModel.ext fun y => ?_
    rw [mem_ev G.chkEmb (g := G.gen) fun q => G.chk_mem_gen, G.mem_val]
    have h1 : ∀ c s, NE ℙ.P t c s → s ∈ G → ev G.gen (G.chkEmb c) = G.val c := fun c s hc hs =>
      ih _ (G.mem_val.2 ⟨c, s, hc, hs, rfl⟩) _ (G.chkEmb.mem_iff.2 (hT t ht c s hc)) ((hF c _ (hT t ht c s hc)).2 rfl)
    constructor
    · rintro ⟨c, s, hc, hs, rfl⟩; exact ⟨c, s, hc, hs, h1 c s hc hs⟩
    · rintro ⟨c, s, hc, hs, rfl⟩; exact ⟨c, s, hc, hs, (h1 c s hc hs).symm⟩
  exact key _ _ (G.chkEmb.mem_iff.2 ha) ((hF a _ ha).2 rfl)

/-- A transitive class of the model of names that contains the ground model and the generic filter and satisfies ZF is the whole model: the
values of names can be computed in the class. -/
theorem Generic.mem_of_isZF {ℙ : ForcingNotion V} (G : Generic ℙ) {N : G.Ext → Prop} (hN : ∀ x y, N x → y ∈ x → N y)
    (hV : ∀ x, N (G.chkEmb x)) (hg : N G.gen) [IsZF (classSub N)] (w : G.Ext) : N w := by
  let e' : EndEmb V (classSub N) := ⟨fun x => ⟨G.chkEmb x, hV x⟩, fun x y => by
      rw [← SetModel.coe_mem_coe]; exact G.chkEmb.mem_iff,
    fun x y h => G.chkEmb.inj (congrArg Subtype.val h), fun x u hu => by
      obtain ⟨y, -, h⟩ := G.chkEmb.mem_map.1 (SetModel.coe_mem_coe.2 hu)
      exact ⟨y, Subtype.ext h⟩⟩
  obtain ⟨a, rfl⟩ := G.val_surjective w
  have h1 : classEmb hN (ev ⟨G.gen, hg⟩ (e' a)) = G.val a := by
    rw [EndEmb.map_ev]; exact G.ev_gen a
  rw [← h1]; exact (ev ⟨G.gen, hg⟩ (e' a) : classSub N).2

end ZF

section ZFC

variable [IsZFC V]

/-- The model of names is the generic extension. -/
theorem Generic.isGenExt {ℙ : ForcingNotion V} (G : Generic ℙ) : IsGenExt G.carrier G.Ext G.chkEmb := by
  refine ⟨fun x y => G.chkEmb.mem_iff, fun x w hw => ?_, G.gen, fun w => G.mem_gen, fun N hN hV hg hZ w => G.mem_of_isZF hN hV hg w⟩
  obtain ⟨y, -, rfl⟩ := G.chkEmb.mem_map.1 hw
  exact ⟨y, rfl⟩

namespace IsGenExt

variable {ℙ : ForcingNotion V} {G : Generic ℙ} {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}

/-- The embedding of the ground model. -/
def emb {G : Set V} (h : IsGenExt G W i) : EndEmb V W where
  toFun := i
  mem_iff' := h.mem_iff
  inj x y hxy := SetModel.ext fun z => by rw [← h.mem_iff, ← h.mem_iff z y, hxy]
  exists_eq' := h.trans

omit [IsZFC W] in
@[simp] theorem emb_apply {G : Set V} (h : IsGenExt G W i) (x : V) : h.emb x = i x := rfl

/-- Every generic extension is isomorphic over the ground model to the model of names. -/
theorem exists_equiv (h : IsGenExt G.carrier W i) : ∃ e : G.Ext ≃[L] W, ∀ x, e (G.chkEmb x) = i x := by
  obtain ⟨g, hg, hmin⟩ := h.minimal
  have hg' : ∀ q, h.emb q ∈ g ↔ q ∈ G := fun q => by
    rw [hg]
    constructor
    · rintro ⟨p, hp, h1⟩; exact h.emb.inj h1 ▸ hp
    · exact fun hq => ⟨q, hq, rfl⟩
  let E : EndEmb G.Ext W := Generic.evEmb h.emb hg'
  have hE : ∀ x, E (G.chkEmb x) = i x := fun x => Generic.evEmb_chk h.emb hg' x
  -- the range of `E` is a transitive model of ZFC
  let N : W → Prop := fun w => ∃ y, w = E y
  let f : G.Ext ≃ classSub N := Equiv.ofBijective (fun y => ⟨E y, y, rfl⟩)
    ⟨fun y z hyz => E.inj (congrArg Subtype.val hyz), fun ⟨w, y, hy⟩ => ⟨y, Subtype.ext hy.symm⟩⟩
  let F : G.Ext ≃[L] classSub N := equivOfMem f fun x y => by rw [← SetModel.coe_mem_coe]; exact E.mem_iff
  have hN : ∀ w, N w := by
    refine hmin N (fun x y => ?_) (fun x => ⟨_, (hE x).symm⟩) ⟨G.gen, ?_⟩ (IsZFC.of_equiv F)
    · rintro ⟨x, rfl⟩ hy; exact E.exists_eq' _ _ hy
    · refine SetModel.ext fun w => ?_
      rw [hg, E.mem_map]
      constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨_, G.mem_gen.2 ⟨p, hp, rfl⟩, (hE p).symm⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hy
        exact ⟨p, hp, hE p⟩
  exact ⟨equivOfMem (Equiv.ofBijective E ⟨E.inj, fun w => let ⟨y, hy⟩ := hN w; ⟨y, hy.symm⟩⟩) fun x y => E.mem_iff, hE⟩

/-- A generic extension has the ordinals of the ground model. -/
theorem exists_eq_of_isOrd {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G) (h : IsGenExt G W i) {α : W}
    (hα : IsOrd α) : ∃ β, i β = α := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG' : IsGen ℙ.P ℙ.R G := hG
  obtain ⟨e, he⟩ := exists_equiv (G := hG'.generic) h
  let E : EndEmb hG'.generic.Ext W := ⟨e, fun _ _ => mem_equiv e, e.injective, fun _ u _ => ⟨e.symm u, (e.apply_symm_apply u).symm⟩⟩
  obtain ⟨a, rfl⟩ := e.surjective α
  obtain ⟨β, rfl⟩ := hG'.generic.exists_eq_chk_of_isOrd (E.isOrd_iff.1 hα)
  exact ⟨β, (he β).symm⟩

end IsGenExt

/-- Over a countable model every condition of a poset belongs to a generic filter `G`, and the extension `V[G]` exists. -/
theorem exists_isGenExt [Countable V] {P R p : V} (hP : IsPoset P R) (hp : p ∈ P) :
    ∃ G : Set V, IsGen P R G ∧ p ∈ G ∧ ∃ (W : Type u) (_ : L.Structure W) (_ : IsZFC W) (i : V → W), IsGenExt G W i := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  obtain ⟨G, hG⟩ := exists_generic ℙ hp
  exact ⟨G.carrier, G.isGen, hG, G.Ext, inferInstance, inferInstance, G.chkEmb, G.isGenExt⟩

/-- Two generic extensions by the same filter are isomorphic over the ground model. -/
theorem IsGenExt.exists_equiv_of {P R : V} {G : Set V} (hP : IsPoset P R) (hG : IsGen P R G) {W U : Type u} [L.Structure W] [L.Structure U]
    [IsZFC W] [IsZFC U] {i : V → W} {k : V → U} (hi : IsGenExt G W i) (hk : IsGenExt G U k) : ∃ e : W ≃[L] U, ∀ x, e (i x) = k x := by
  let ℙ : ForcingNotion V := ⟨P, R, hP⟩
  have hG' : IsGen ℙ.P ℙ.R G := hG
  obtain ⟨e, he⟩ := exists_equiv (G := hG'.generic) hi
  obtain ⟨f, hf⟩ := exists_equiv (G := hG'.generic) hk
  exact ⟨f.comp e.symm, fun x => by rw [← he, ← hf]; exact congrArg f (e.symm_apply_apply _)⟩

end ZFC

end SetModel
