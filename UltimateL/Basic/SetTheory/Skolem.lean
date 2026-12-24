module

public import UltimateL.Basic.SetTheory.Closure
public import UltimateL.Basic.SetTheory.Reflection
public import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Elementary submodels inside a model of set theory

Let `B` be a transitive set closed under pairs and subsets of products, `g` a choice function on the
nonempty subsets of `B`, and `c ∈ B`. The structure `(B, ∈, g, c)` stands for a rank-initial segment of the
universe with a well-order (`g D` is the least element of `D`) and parameters coded in `c`.

* `Sk B g c` is the countable set of its Skolem functions `B → B`: the least set of functions that
  contains the identity, the two projections of pairs, the constant `c`, the truth functions of `∈` and `=`
  and of the propositional connectives, and is closed under composition, pairing and the choice of
  witnesses.
* `IsElem B g c X` says that `X` is an elementary submodel: a nonempty subset of `B` closed under pairs and
  Skolem functions.
* `SkF` and `SkP` are the operations and the predicates on `B` given by Skolem functions; they contain the
  truth in any element of `B` of every formula of the language (`SkP.rIn`). So the elements of
  an elementary submodel in `V_Θ`, for a reflecting `Θ` coded in `c`, form an elementary submodel of the
  universe (`IsElem.elementary`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Projections of pairs -/

/-- The first component of a pair. -/
noncomputable def pfst (x : V) : V := sUnion (sep (sUnion x) fun a => ∃ b, x = opair a b)

/-- The second component of a pair. -/
noncomputable def psnd (x : V) : V := sUnion (sep (sUnion x) fun b => ∃ a, x = opair a b)

@[simp] theorem pfst_opair (a b : V) : pfst (opair a b) = a := ext fun z => by
  rw [pfst, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨-, d, h⟩ := (mem_sep).1 hy
    rwa [(opair_inj.1 h).1]
  · exact fun hz => ⟨a, (mem_sep).2 ⟨mem_sUnion.2 ⟨upair a a, by simp [opair], by simp⟩, b, rfl⟩, hz⟩

@[simp] theorem psnd_opair (a b : V) : psnd (opair a b) = b := ext fun z => by
  rw [psnd, mem_sUnion]
  constructor
  · rintro ⟨y, hy, hz⟩
    obtain ⟨-, d, h⟩ := (mem_sep).1 hy
    rwa [(opair_inj.1 h).2]
  · exact fun hz => ⟨b, (mem_sep).2 ⟨mem_sUnion.2 ⟨upair a b, by simp [opair], by simp⟩, a, rfl⟩, hz⟩

@[defn] protected theorem DT.pfst {f : (Fin n → V) → V} (hf : DT f) : DT fun c => pfst (f c) := by
  unfold SetModel.pfst; prove_def

@[defn] protected theorem DT.psnd {f : (Fin n → V) → V} (hf : DT f) : DT fun c => psnd (f c) := by
  unfold SetModel.psnd; prove_def

theorem pfst_of_ne {x : V} (h : ¬ ∃ a b, x = opair a b) : pfst x = ∅ := by
  refine eq_empty_iff.2 fun z hz => ?_
  rw [pfst, mem_sUnion] at hz
  obtain ⟨y, hy, -⟩ := hz
  obtain ⟨-, a, ha⟩ := (mem_sep).1 hy
  exact h ⟨y, a, ha⟩

theorem psnd_of_ne {x : V} (h : ¬ ∃ a b, x = opair a b) : psnd x = ∅ := by
  refine eq_empty_iff.2 fun z hz => ?_
  rw [psnd, mem_sUnion] at hz
  obtain ⟨y, hy, -⟩ := hz
  obtain ⟨-, a, ha⟩ := (mem_sep).1 hy
  exact h ⟨a, y, ha⟩

/-! ### Skolem functions -/

/-- The truth value of `p`: the empty set if `p` is true. -/
noncomputable def tr (p : Prop) : V := sep (succ ∅) fun _ => ¬ p

@[defn] protected theorem DT.tr {P : (Fin n → V) → Prop} (hP : DP P) : DT fun c => tr (V := V) (P c) := by
  have hP' : DP fun c : Fin (n + 1) → V => P (Fin.init c) := hP.init
  unfold SetModel.tr; prove_def

@[simp] theorem tr_eq_empty {p : Prop} : tr (V := V) p = ∅ ↔ p := by
  rw [eq_empty_iff]
  simp only [tr]
  constructor
  · intro h
    by_contra hp
    exact h ∅ ((mem_sep (DP.const _)).2 ⟨mem_succ.2 (.inr rfl), hp⟩)
  · exact fun hp z hz => ((mem_sep (DP.const _)).1 hz).2 hp

theorem tr_mem {B : V} (h0 : ∅ ∈ B) (h1 : succ ∅ ∈ B) (p : Prop) : tr (V := V) p ∈ B := by
  by_cases hp : p
  · rwa [tr_eq_empty.2 hp]
  · rwa [show tr (V := V) p = succ ∅ from ext fun z => by
      rw [tr, mem_sep (DP.const _)]; simp [hp] ]

/-- The basic Skolem functions. -/
noncomputable def skBase (B c : V) : V :=
  upair (lam B fun x => x) (lam B pfst) ∪ upair (lam B psnd) (lam B fun _ => c) ∪
    (upair (lam B fun x => tr (pfst x ∈ psnd x)) (lam B fun x => tr (pfst x = psnd x)) ∪
      upair (lam B fun x => tr (x ≠ ∅)) (lam B fun x => tr (pfst x = ∅ ∧ psnd x = ∅)))

/-- The composition, the pairing, and the choice of witnesses. -/
noncomputable def skOp (B g f h : V) : V :=
  upair (lam B fun x => app f (app h x)) (lam B fun x => opair (app f x) (app h x)) ∪
    upair (lam B fun x => app g (sep B fun u => app f (opair x u) = ∅))
      (lam B fun x => app g (sep B fun u => app f (opair x u) = ∅))

/-- The set of the Skolem functions of `(B, ∈, g, c)`. -/
noncomputable def Sk (B g c : V) : V := clo (skOp B g) (skBase B c)

@[defn] protected theorem DT.Sk {b g c : (Fin n → V) → V} (hb : DT b) (hg : DT g) (hc : DT c) :
    DT fun d => Sk (b d) (g d) (c d) := by
  unfold SetModel.Sk SetModel.skOp SetModel.skBase SetModel.pfst SetModel.psnd; prove_def

/-- The conditions on the structure `(B, ∈, g, c)`. -/
structure IsAlg (B g c : V) : Prop where
  trans : IsTrans B
  empty_mem : ∅ ∈ B
  one_mem : succ ∅ ∈ B
  opair_mem : ∀ x y, x ∈ B → y ∈ B → opair x y ∈ B
  prod_mem : ∀ x y, x ∈ B → y ∈ B → prod x y ∈ B
  subset_mem : ∀ x y, x ⊆ y → y ∈ B → x ∈ B
  choice : IsFunc g (power B) B
  choice_mem : ∀ D, D ⊆ B → D ≠ ∅ → app g D ∈ D
  const_mem : c ∈ B

namespace IsAlg

variable {B g c : V} (hB : IsAlg B g c)

include hB

theorem pfst_mem {x : V} (hx : x ∈ B) : pfst x ∈ B := by
  by_cases h : ∃ a b, x = opair a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [pfst_opair]
    exact hB.trans _ (hB.trans _ hx (upair a a) (by simp [opair])) _ (by simp)
  · rw [show pfst x = ∅ from ext fun z => by
      rw [pfst, mem_sUnion]
      refine iff_of_false ?_ (notMem_empty z)
      rintro ⟨y, hy, -⟩
      obtain ⟨-, d, hd⟩ := (mem_sep).1 hy
      exact h ⟨y, d, hd⟩]
    exact hB.empty_mem

theorem psnd_mem {x : V} (hx : x ∈ B) : psnd x ∈ B := by
  by_cases h : ∃ a b, x = opair a b
  · obtain ⟨a, b, rfl⟩ := h
    rw [psnd_opair]
    exact hB.trans _ (hB.trans _ hx (upair a b) (by simp [opair])) _ (by simp)
  · rw [show psnd x = ∅ from ext fun z => by
      rw [psnd, mem_sUnion]
      refine iff_of_false ?_ (notMem_empty z)
      rintro ⟨y, hy, -⟩
      obtain ⟨-, d, hd⟩ := (mem_sep).1 hy
      exact h ⟨d, y, hd⟩]
    exact hB.empty_mem

theorem tr_mem (p : Prop) : tr (V := V) p ∈ B := SetModel.tr_mem hB.empty_mem hB.one_mem p

end IsAlg

section Sk

variable {B g c : V}

theorem skOp_def : DT fun d : Fin 2 → V => skOp B g (d 0) (d 1) := by unfold skOp; prove_def

theorem skBase_subset : skBase B c ⊆ Sk B g c := subset_clo skOp_def

theorem skOp_subset {f h : V} (hf : f ∈ Sk B g c) (hh : h ∈ Sk B g c) : skOp B g f h ⊆ Sk B g c :=
  clo_closed skOp_def hf hh

theorem Sk.comp_mem {f h : V} (hf : f ∈ Sk B g c) (hh : h ∈ Sk B g c) :
    lam B (fun x => app f (app h x)) ∈ Sk B g c := skOp_subset hf hh _ (by simp [skOp])

theorem Sk.pair_mem {f h : V} (hf : f ∈ Sk B g c) (hh : h ∈ Sk B g c) :
    lam B (fun x => opair (app f x) (app h x)) ∈ Sk B g c := skOp_subset hf hh _ (by simp [skOp])

theorem Sk.wit_mem {f : V} (hf : f ∈ Sk B g c) :
    lam B (fun x => app g (sep B fun u => app f (opair x u) = ∅)) ∈ Sk B g c :=
  skOp_subset hf hf _ (by simp [skOp])

theorem Sk.isFunc (hB : IsAlg B g c) {f : V} (hf : f ∈ Sk B g c) : IsFunc f B B := by
  refine clo_induction skOp_def (Q := fun f => IsFunc f B B) (by prove_def) (fun f hf => ?_)
    (fun f h _ _ hf hh k hk => ?_) f hf
  · simp only [skBase, mem_union, mem_upair] at hf
    rcases hf with ((rfl | rfl) | (rfl | rfl)) | ((rfl | rfl) | (rfl | rfl)) <;>
      refine (isFn_lam _ (by prove_def)).isFunc fun x hx => ?_ <;>
      rw [app_lam hx (by prove_def)]
    · exact hx
    · exact hB.pfst_mem hx
    · exact hB.psnd_mem hx
    · exact hB.const_mem
    all_goals exact hB.tr_mem _
  · simp only [skOp, mem_union, mem_upair, or_self] at hk
    rcases hk with (rfl | rfl) | rfl <;> refine (isFn_lam _).isFunc fun x hx => ?_ <;> rw [app_lam hx]
    · exact hf.app_mem (hh.app_mem hx)
    · exact hB.opair_mem _ _ (hf.app_mem hx) (hh.app_mem hx)
    · exact hB.choice.app_mem (mem_power.2 fun z hz => ((mem_sep).1 hz).1)

theorem Sk.app_mem (hB : IsAlg B g c) {f x : V} (hf : f ∈ Sk B g c) (hx : x ∈ B) : app f x ∈ B :=
  (Sk.isFunc hB hf).app_mem hx

/-! ### Operations and predicates given by Skolem functions -/

variable (B g c) in
/-- The operation `F` on `B` is given by a Skolem function. -/
def SkF (F : V → V) : Prop := ∃ f, f ∈ Sk B g c ∧ ∀ x, x ∈ B → F x = app f x

variable (B g c) in
/-- The truth of the predicate `P` on `B` is given by a Skolem function. -/
def SkP (P : V → Prop) : Prop := ∃ f, f ∈ Sk B g c ∧ ∀ x, x ∈ B → (P x ↔ app f x = ∅)

namespace SkF

variable {F G : V → V}

theorem mem (hB : IsAlg B g c) (h : SkF B g c F) {x : V} (hx : x ∈ B) : F x ∈ B := by
  obtain ⟨f, hf, h⟩ := h
  rw [h x hx]; exact Sk.app_mem hB hf hx

theorem congr (h : SkF B g c F) (h' : ∀ x, x ∈ B → G x = F x) : SkF B g c G :=
  let ⟨f, hf, h⟩ := h; ⟨f, hf, fun x hx => (h' x hx).trans (h x hx)⟩

theorem id : SkF B g c fun x => x :=
  ⟨_, skBase_subset _ (by simp [skBase]), fun x hx => (app_lam (F := fun x => x) hx).symm⟩

theorem const : SkF B g c fun _ => c :=
  ⟨lam B fun _ => c, skBase_subset _ (by simp [skBase]), fun x hx => (app_lam (F := fun _ => c) hx).symm⟩

theorem comp (hB : IsAlg B g c) (hF : SkF B g c F) (hG : SkF B g c G) : SkF B g c fun x => F (G x) := by
  obtain ⟨f, hf, h⟩ := hF
  obtain ⟨k, hk, h'⟩ := hG
  exact ⟨_, Sk.comp_mem hf hk, fun x hx => by
    dsimp only; rw [app_lam hx, h' x hx, h _ (Sk.app_mem hB hk hx)]⟩

theorem app {f : V} (hB : IsAlg B g c) (hf : f ∈ Sk B g c) (hG : SkF B g c G) :
    SkF B g c fun x => SetModel.app f (G x) := comp hB ⟨f, hf, fun _ _ => rfl⟩ hG

theorem pair (hF : SkF B g c F) (hG : SkF B g c G) : SkF B g c fun x => opair (F x) (G x) := by
  obtain ⟨f, hf, h⟩ := hF
  obtain ⟨k, hk, h'⟩ := hG
  exact ⟨_, Sk.pair_mem hf hk, fun x hx => by
    dsimp only; rw [app_lam hx, h x hx, h' x hx]⟩

theorem fst (hB : IsAlg B g c) (hF : SkF B g c F) : SkF B g c fun x => pfst (F x) :=
  comp hB (F := pfst) ⟨lam B pfst, skBase_subset _ (by simp [skBase]), fun x hx =>
    (app_lam hx (by prove_def)).symm⟩ hF

theorem snd (hB : IsAlg B g c) (hF : SkF B g c F) : SkF B g c fun x => psnd (F x) :=
  comp hB (F := psnd) ⟨lam B psnd, skBase_subset _ (by simp [skBase]), fun x hx =>
    (app_lam hx (by prove_def)).symm⟩ hF

end SkF

namespace SkP

variable {P Q : V → Prop} {F G : V → V}

theorem congr (h : SkP B g c P) (h' : ∀ x, x ∈ B → (Q x ↔ P x)) : SkP B g c Q :=
  let ⟨f, hf, h⟩ := h; ⟨f, hf, fun x hx => (h' x hx).trans (h x hx)⟩

/-- A predicate given by a basic Skolem function. -/
theorem of_base (hB : IsAlg B g c) (hP : DP fun d : Fin 1 → V => P (d 0))
    (h : lam B (fun x => tr (P x)) ∈ skBase B c) (hF : SkF B g c F) : SkP B g c fun x => P (F x) := by
  obtain ⟨f, hf, h'⟩ := hF
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine ⟨_, Sk.comp_mem (skBase_subset _ h) hf, fun x hx => ?_⟩
  dsimp only; rw [app_lam hx, app_lam (Sk.app_mem hB hf hx), tr_eq_empty, h' x hx]

theorem mem (hB : IsAlg B g c) (hF : SkF B g c F) (hG : SkF B g c G) : SkP B g c fun x => F x ∈ G x :=
  (of_base hB (P := fun x => pfst x ∈ psnd x) (by prove_def) (by simp [skBase])
    (hF.pair hG)).congr fun x _ => by simp

theorem eq (hB : IsAlg B g c) (hF : SkF B g c F) (hG : SkF B g c G) : SkP B g c fun x => F x = G x :=
  (of_base hB (P := fun x => pfst x = psnd x) (by prove_def) (by simp [skBase])
    (hF.pair hG)).congr fun x _ => by simp

theorem not (hB : IsAlg B g c) (h : SkP B g c P) : SkP B g c fun x => ¬ P x := by
  obtain ⟨f, hf, h⟩ := h
  exact (of_base hB (P := fun x => x ≠ ∅) (by prove_def) (by simp [skBase])
    ⟨f, hf, fun _ _ => rfl⟩).congr fun x hx => not_congr (h x hx)

theorem and (hB : IsAlg B g c) (hP : SkP B g c P) (hQ : SkP B g c Q) : SkP B g c fun x => P x ∧ Q x := by
  obtain ⟨f, hf, h⟩ := hP
  obtain ⟨k, hk, h'⟩ := hQ
  exact (of_base hB (P := fun x => pfst x = ∅ ∧ psnd x = ∅) (by prove_def)
    (by simp [skBase]) (SkF.pair ⟨f, hf, fun _ _ => rfl⟩ ⟨k, hk, fun _ _ => rfl⟩)).congr fun x hx => by
      simp [h x hx, h' x hx]

theorem or (hB : IsAlg B g c) (hP : SkP B g c P) (hQ : SkP B g c Q) : SkP B g c fun x => P x ∨ Q x :=
  (not hB (and hB (not hB hP) (not hB hQ))).congr fun _ _ => by tauto

theorem imp (hB : IsAlg B g c) (hP : SkP B g c P) (hQ : SkP B g c Q) : SkP B g c fun x => P x → Q x :=
  (not hB (and hB hP (not hB hQ))).congr fun _ _ => by tauto

theorem iff (hB : IsAlg B g c) (hP : SkP B g c P) (hQ : SkP B g c Q) : SkP B g c fun x => P x ↔ Q x :=
  (and hB (imp hB hP hQ) (imp hB hQ hP)).congr fun _ _ => by tauto

theorem comp (hB : IsAlg B g c) (hP : SkP B g c P) (hG : SkF B g c G) : SkP B g c fun x => P (G x) := by
  obtain ⟨f, hf, h⟩ := hP
  obtain ⟨k, hk, h'⟩ := hG
  exact ⟨_, Sk.comp_mem hf hk, fun x hx => by
    dsimp only; rw [app_lam hx, h' x hx, h _ (Sk.app_mem hB hk hx)]⟩

end SkP

/-- The witnesses chosen by a Skolem function. -/
theorem exists_witness (hB : IsAlg B g c) {P : V → V → Prop}
    (h : SkP B g c fun z => P (pfst z) (psnd z)) : ∃ W, SkF B g c W ∧
      ∀ x, x ∈ B → (∃ u, u ∈ B ∧ P x u) → P x (W x) := by
  obtain ⟨f, hf, h⟩ := h
  have hm : ∀ x u, u ∈ sep B (fun u => app f (opair x u) = ∅) ↔ u ∈ B ∧ app f (opair x u) = ∅ :=
    fun x u => mem_sep
  have h1 : ∀ x u, x ∈ B → u ∈ B → (P x u ↔ app f (opair x u) = ∅) := fun x u hx hu => by
    have := h _ (hB.opair_mem x u hx hu)
    simpa only [pfst_opair, psnd_opair] using this
  refine ⟨fun x => app g (sep B fun u => app f (opair x u) = ∅), ⟨_, Sk.wit_mem hf, fun x hx =>
    (app_lam (F := fun x => app g (sep B fun u => app f (opair x u) = ∅)) hx).symm⟩, ?_⟩
  rintro x hx ⟨u, hu, hP⟩
  obtain ⟨h2, h3⟩ := (hm x _).1 (hB.choice_mem _ (fun z hz => ((hm x z).1 hz).1)
    (nonempty_iff.2 ⟨u, (hm x u).2 ⟨hu, (h1 x u hx hu).1 hP⟩⟩))
  exact (h1 x _ hx h2).2 h3

theorem SkP.ex (hB : IsAlg B g c) {P : V → V → Prop} (h : SkP B g c fun z => P (pfst z) (psnd z)) :
    SkP B g c fun x => ∃ u, u ∈ B ∧ P x u := by
  obtain ⟨W, hW, hW'⟩ := exists_witness hB h
  refine (SkP.comp hB h (SkF.pair .id hW)).congr fun x hx => ?_
  rw [pfst_opair, psnd_opair]
  exact ⟨hW' x hx, fun h => ⟨_, hW.mem hB hx, h⟩⟩

theorem SkP.all (hB : IsAlg B g c) {P : V → V → Prop} (h : SkP B g c fun z => P (pfst z) (psnd z)) :
    SkP B g c fun x => ∀ u, u ∈ B → P x u :=
  (SkP.not hB (SkP.ex hB (P := fun x u => ¬ P x u) (SkP.not hB h))).congr fun _ _ => by
    push Not; rfl

/-- An operation whose graph is given by a Skolem function is given by a Skolem function. -/
theorem SkF.of_graph (hB : IsAlg B g c) {F : V → V} (hF : ∀ x, x ∈ B → F x ∈ B)
    (h : SkP B g c fun z => psnd z = F (pfst z)) : SkF B g c F := by
  obtain ⟨W, hW, hW'⟩ := exists_witness hB (P := fun x u => u = F x) h
  exact hW.congr fun x hx => (hW' x hx ⟨_, hF x hx, rfl⟩).symm

/-- The function `u ↦ f ⟨x, u⟩` on `W`, cut to the arguments with a value in `W'`, as a function of
`⟨x, ⟨W, W'⟩⟩`. -/
noncomputable def cut (f z : V) : V := sep (prod (pfst (psnd z)) (psnd (psnd z))) fun p =>
  psnd p = app f (opair (pfst z) (pfst p))

theorem mem_cut {f x W W' p : V} : p ∈ cut f (opair x (opair W W')) ↔
    ∃ u, u ∈ W ∧ app f (opair x u) ∈ W' ∧ p = opair u (app f (opair x u)) := by
  rw [cut, mem_sep]
  simp only [pfst_opair, psnd_opair]
  constructor
  · rintro ⟨h, h'⟩
    obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 h
    simp only [pfst_opair, psnd_opair] at h'
    exact ⟨a, ha, h' ▸ hb, by rw [← h']⟩
  · rintro ⟨u, h1, h2, rfl⟩
    exact ⟨opair_mem_prod.2 ⟨h1, h2⟩, by simp⟩

theorem opair_mem_cut {f x W W' u v : V} : opair u v ∈ cut f (opair x (opair W W')) ↔
    u ∈ W ∧ v ∈ W' ∧ v = app f (opair x u) := by
  rw [mem_cut]
  constructor
  · rintro ⟨u', h1, h2, h3⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    exact ⟨h1, h2, rfl⟩
  · rintro ⟨h1, h2, rfl⟩; exact ⟨u, h1, h2, rfl⟩

theorem skF_cut (hB : IsAlg B g c) {f : V} (hf : f ∈ Sk B g c) : SkF B g c (cut f) := by
  have hmem : ∀ z, z ∈ B → cut f z ∈ B := fun z hz => hB.subset_mem _ _ (fun p hp => ((mem_sep).1 hp).1)
    (hB.prod_mem _ _ (hB.pfst_mem (hB.psnd_mem hz)) (hB.psnd_mem (hB.psnd_mem hz)))
  refine SkF.of_graph hB hmem ?_
  have key : SkP B g c fun z => ∀ p, p ∈ B → (p ∈ psnd z ↔ ∃ u, u ∈ B ∧ ∃ v, v ∈ B ∧
      (p = opair u v ∧ (u ∈ pfst (psnd (pfst z)) ∧ (v ∈ psnd (psnd (pfst z)) ∧
        v = app f (opair (pfst (pfst z)) u))))) := by
    prove_sk
  refine key.congr fun z hz => ?_
  have h1 := hB.pfst_mem hz
  have h2 := hB.psnd_mem hz
  have h3 : ∀ p, p ∈ cut f (pfst z) ↔ ∃ u, u ∈ B ∧ ∃ v, v ∈ B ∧
      (p = opair u v ∧ (u ∈ pfst (psnd (pfst z)) ∧ (v ∈ psnd (psnd (pfst z)) ∧
        v = app f (opair (pfst (pfst z)) u)))) := fun p => by
    rw [cut, mem_sep]
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 h
      simp only [pfst_opair, psnd_opair] at h'
      exact ⟨a, hB.trans _ (hB.pfst_mem (hB.psnd_mem h1)) _ ha, b,
        hB.trans _ (hB.psnd_mem (hB.psnd_mem h1)) _ hb, rfl, ha, hb, h'⟩
    · rintro ⟨u, -, v, -, rfl, h5, h6, h7⟩
      exact ⟨opair_mem_prod.2 ⟨h5, h6⟩, by simpa using h7⟩
  constructor
  · intro h p _
    rw [h, h3]
  · intro h
    refine ext fun p => ?_
    by_cases hp : p ∈ B
    · rw [h p hp, h3]
    · exact ⟨fun h' => (hp (hB.trans _ h2 _ h')).elim, fun h' => (hp (hB.trans _ (hmem _ h1) _ h')).elim⟩

/-- The truth in an element of `B` of a formula of the language. -/
theorem SkP.rIn (hB : IsAlg B g c) {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ {A : V → V}
    {v : Fin n → V → V}, SkF B g c A → (∀ i, SkF B g c (v i)) →
      SkP B g c fun x => RIn (A x) φ fun i => v i x := by
  have htv : ∀ {n : ℕ} {v : Fin n → V → V} (_ : ∀ i, SkF B g c (v i)) (t : L.Term (Empty ⊕ Fin n)),
      SkF B g c fun x => tv t fun i => v i x := by
    intro n v hv t
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => exact hv i
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ _ => (SkP.not hB (SkP.eq hB .id .id)).congr fun _ _ => by simp [RIn]
  | equal s t => exact fun _ hv => SkP.eq hB (htv hv s) (htv hv t)
  | rel r ts =>
    intro A v _ hv
    cases r
    exact SkP.mem hB (htv hv (ts 0)) (htv hv (ts 1))
  | imp φ ψ ih₁ ih₂ => exact fun hA hv => SkP.imp hB (ih₁ hA hv) (ih₂ hA hv)
  | @all n φ ih =>
    intro A v hA hv
    refine (SkP.all hB (P := fun x u => u ∈ A x → RIn (A x) φ (Fin.snoc (fun i => v i x) u))
      (SkP.imp hB (SkP.mem hB (SkF.snd hB .id) (SkF.comp hB hA (SkF.fst hB .id))) ?_)).congr
        fun x hx => ⟨fun h u _ => h u, fun h u hu => h u (hB.trans _ (hA.mem hB hx) _ hu) hu⟩
    refine (ih (A := fun z => A (pfst z)) (v := Fin.snoc (fun i z => v i (pfst z)) psnd)
      (SkF.comp hB hA (SkF.fst hB .id)) fun i => ?_).congr fun x hx =>
        iff_of_eq (congrArg _ (funext fun i => ?_))
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using SkF.snd hB .id
      · simpa using SkF.comp hB (hv i) (SkF.fst hB .id)
    · refine Fin.lastCases ?_ (fun i => ?_) i <;> simp

/-! ### Elementary submodels -/

variable (B g c) in
/-- The class `X` is an elementary submodel of `(B, ∈, g, c)`: it is a nonempty part of `B` closed under pairs
and under the Skolem functions. -/
structure SkClosed (X : V → Prop) : Prop where
  subset : ∀ x, X x → x ∈ B
  nonempty : ∃ x, X x
  opair : ∀ x y, X x → X y → X (opair x y)
  app : ∀ f, f ∈ Sk B g c → ∀ x, X x → X (app f x)

variable (B g c) in
/-- The set `X` is an elementary submodel of `(B, ∈, g, c)`. -/
def IsElem (X : V) : Prop := X ⊆ B ∧ (∃ x, x ∈ X) ∧ (∀ x y, x ∈ X → y ∈ X → SetModel.opair x y ∈ X) ∧
  ∀ f, f ∈ Sk B g c → ∀ x, x ∈ X → SetModel.app f x ∈ X

@[defn] protected theorem DP.isElem {b g c x : (Fin n → V) → V} (hb : DT b) (hg : DT g) (hc : DT c)
    (hx : DT x) : DP fun d => IsElem (b d) (g d) (c d) (x d) := by unfold IsElem; prove_def

theorem isElem_iff {X : V} : IsElem B g c X ↔ SkClosed B g c fun x => x ∈ X :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

namespace SkClosed

variable {X : V → Prop}

theorem skF (hX : SkClosed B g c X) {F : V → V} (hF : SkF B g c F) {x : V} (hx : X x) : X (F x) := by
  obtain ⟨f, hf, h⟩ := hF
  rw [h x (hX.subset x hx)]; exact hX.app f hf x hx

theorem const (hX : SkClosed B g c X) : X c := by
  obtain ⟨x, hx⟩ := hX.nonempty
  exact hX.skF (F := fun _ => c) .const hx

theorem fst (hB : IsAlg B g c) (hX : SkClosed B g c X) {x : V} (hx : X x) : X (pfst x) :=
  hX.skF (SkF.fst hB .id) hx

theorem snd (hB : IsAlg B g c) (hX : SkClosed B g c X) {x : V} (hx : X x) : X (psnd x) :=
  hX.skF (SkF.snd hB .id) hx

theorem exists_mem (hB : IsAlg B g c) (hX : SkClosed B g c X) {P : V → V → Prop}
    (hP : SkP B g c fun z => P (pfst z) (psnd z)) {x : V} (hx : X x) (h : ∃ u, u ∈ B ∧ P x u) :
    ∃ u, X u ∧ P x u := by
  obtain ⟨W, hW, h'⟩ := exists_witness hB hP
  exact ⟨W x, hX.skF hW hx, h' x (hX.subset x hx) h⟩

/-- The cut functions of a Skolem function are in every elementary submodel that contains their
parameters. -/
theorem cut (hB : IsAlg B g c) (hX : SkClosed B g c X) {f x W W' : V} (hf : f ∈ Sk B g c) (hx : X x)
    (hW : X W) (hW' : X W') : X (cut f (SetModel.opair x (SetModel.opair W W'))) :=
  hX.skF (skF_cut hB hf) (hX.opair _ _ hx (hX.opair _ _ hW hW'))

end SkClosed

/-- A finite tuple coded by iterated pairs. -/
noncomputable def tup (e : V) : ∀ {n : ℕ}, (Fin n → V) → V
  | 0, _ => e
  | _ + 1, c => opair (tup e (Fin.init c)) (c (Fin.last _))

theorem exists_tup_proj (hB : IsAlg B g c) (e : V) : ∀ n : ℕ, ∃ v : Fin n → V → V,
    (∀ i, SkF B g c (v i)) ∧ ∀ c : Fin n → V, ∀ i, v i (tup e c) = c i
  | 0 => ⟨fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | n + 1 => by
    obtain ⟨v, h1, h2⟩ := exists_tup_proj hB e n
    refine ⟨Fin.snoc (fun i x => v i (pfst x)) psnd, fun i => ?_, fun c i => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using SkF.snd hB .id
      · simpa using SkF.comp hB (h1 i) (SkF.fst hB .id)
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp [tup]
      · simp [tup, h2, Fin.init]

theorem SkClosed.tup {X : V → Prop} (hX : SkClosed B g c X) {e : V} (he : X e) : ∀ {n : ℕ}
    (c : Fin n → V), (∀ i, X (c i)) → X (tup e c)
  | 0, _, _ => he
  | _ + 1, _, h => hX.opair _ _ (hX.tup he _ fun _ => h _) (h _)

/-- The elements in `V_Θ` of an elementary submodel form an elementary submodel of the universe, when `Θ`
reflects all formulas and `V_Θ` is definable in the algebra. -/
noncomputable def SkClosed.elementary (hB : IsAlg B g c) {X : V → Prop} (hX : SkClosed B g c X) {Θ : V}
    (hΘ : SkF B g c fun _ => Vs Θ) (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) :
    L.ElementarySubstructure V :=
  Substructure.toElementarySubstructure ⟨{x | X x ∧ x ∈ Vs Θ}, fun f => f.elim⟩ fun n φ x a ha => by
    have hd : (default : Empty → V) = Empty.elim := Subsingleton.elim _ _
    rw [hd] at ha ⊢
    let c' : Fin n → V := fun i => (x i : V)
    have hc' : ∀ i, X (c' i) ∧ c' i ∈ Vs Θ := fun i => (x i).2
    -- a witness in `V_Θ`
    have h1 : ∃ u, u ∈ Vs Θ ∧ RIn (Vs Θ) φ (Fin.snoc c' u) := by
      have h2 := (hr n (∼(∀' ∼φ)) c' fun i => (hc' i).2).2 (by
        rw [BoundedFormula.realize_not, BoundedFormula.realize_all]
        exact fun h => h a ha)
      by_contra hcon
      exact h2 fun u hu h => hcon ⟨u, hu, h⟩
    -- a witness in `X`
    obtain ⟨e, he⟩ := hX.nonempty
    obtain ⟨v, hv, hv'⟩ := exists_tup_proj hB e n
    have hBX := hX.skF hΘ he
    have hBB := hX.subset _ hBX
    obtain ⟨u, hu, hu', h3⟩ := hX.exists_mem hB (P := fun x u => u ∈ Vs Θ ∧ RIn (Vs Θ) φ (Fin.snoc (fun i => v i x) u))
      (SkP.and hB (SkP.mem hB (SkF.snd hB .id) hΘ) ((SkP.rIn hB φ (A := fun _ => Vs Θ)
        (v := Fin.snoc (fun i z => v i (pfst z)) psnd) hΘ fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using SkF.snd hB .id
          · simpa using SkF.comp hB (hv i) (SkF.fst hB .id)).congr fun z _ =>
            iff_of_eq (congrArg _ (funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp))))
      (hX.tup he c' fun i => (hc' i).1) (by
        obtain ⟨u, hu, h⟩ := h1
        exact ⟨u, hB.trans _ hBB _ hu, hu, by simpa only [hv'] using h⟩)
    simp only [hv'] at h3
    refine ⟨⟨u, hu, hu'⟩, (hr _ φ _ fun i => ?_).1 h3⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa using hu'
    · simpa using (hc' i).2

theorem SkClosed.mem_elementary (hB : IsAlg B g c) {X : V → Prop} (hX : SkClosed B g c X) {Θ : V}
    (hΘ : SkF B g c fun _ => Vs Θ) (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) {x : V} :
    x ∈ hX.elementary hB hΘ hr ↔ X x ∧ x ∈ Vs Θ := Iff.rfl

/-! ### Hulls -/

variable (B g c) in
/-- The set of the values of the Skolem functions at the pairs from `X` and `Y`. -/
noncomputable def hul (X Y : V) : V :=
  repl (prod (Sk B g c) (prod X Y)) fun z => SetModel.app (pfst z) (psnd z)

@[defn] protected theorem DT.hul {b g c x y : (Fin n → V) → V} (hb : DT b) (hg : DT g) (hc : DT c)
    (hx : DT x) (hy : DT y) : DT fun d => hul (b d) (g d) (c d) (x d) (y d) := by
  unfold SetModel.hul; prove_def

theorem mem_hul {X Y z : V} : z ∈ hul B g c X Y ↔
    ∃ f, f ∈ Sk B g c ∧ ∃ x, x ∈ X ∧ ∃ y, y ∈ Y ∧ z = SetModel.app f (opair x y) := by
  rw [hul, mem_repl]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨f, q, hf, hq, rfl⟩ := mem_prod.1 hw
    obtain ⟨x, y, hx, hy, rfl⟩ := mem_prod.1 hq
    exact ⟨f, hf, x, hx, y, hy, by simp⟩
  · rintro ⟨f, hf, x, hx, y, hy, rfl⟩
    exact ⟨opair f (opair x y), opair_mem_prod.2 ⟨hf, opair_mem_prod.2 ⟨hx, hy⟩⟩, by simp⟩

theorem hul_of_skF (hB : IsAlg B g c) {F : V → V} (hF : SkF B g c F) {X Y x y : V} (hX : X ⊆ B) (hY : Y ⊆ B)
    (hx : x ∈ X) (hy : y ∈ Y) : F (opair x y) ∈ hul B g c X Y := by
  obtain ⟨f, hf, h⟩ := hF
  exact mem_hul.2 ⟨f, hf, x, hx, y, hy, h _ (hB.opair_mem _ _ (hX x hx) (hY y hy))⟩

theorem subset_hul_left (hB : IsAlg B g c) {X Y : V} (hX : X ⊆ B) (hY : Y ⊆ B) (h : ∃ y, y ∈ Y) :
    X ⊆ hul B g c X Y := fun x hx => by
  obtain ⟨y, hy⟩ := h
  simpa using hul_of_skF hB (SkF.fst hB .id) hX hY hx hy

theorem subset_hul_right (hB : IsAlg B g c) {X Y : V} (hX : X ⊆ B) (hY : Y ⊆ B) (h : ∃ x, x ∈ X) :
    Y ⊆ hul B g c X Y := fun y hy => by
  obtain ⟨x, hx⟩ := h
  simpa using hul_of_skF hB (SkF.snd hB .id) hX hY hx hy

/-- The hull of an elementary submodel `X` and a set `Y` any two elements of which are values of Skolem
functions at a third one. -/
theorem isElem_hul (hB : IsAlg B g c) {X Y : V} (hX : IsElem B g c X) (hY : Y ⊆ B) (hY0 : ∃ y, y ∈ Y)
    (hY2 : ∀ y y', y ∈ Y → y' ∈ Y → ∃ w, w ∈ Y ∧ ∃ F G : V → V, SkF B g c F ∧ SkF B g c G ∧
      y = F w ∧ y' = G w) : IsElem B g c (hul B g c X Y) := by
  have hXB := hX.1
  refine ⟨fun z hz => ?_, ?_, fun z z' hz hz' => ?_, fun k hk z hz => ?_⟩
  · obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
    exact Sk.app_mem hB hf (hB.opair_mem _ _ (hXB x hx) (hY y hy))
  · obtain ⟨x, hx⟩ := hX.2.1
    exact ⟨x, subset_hul_left hB hXB hY hY0 x hx⟩
  · obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
    obtain ⟨f', hf', x', hx', y', hy', rfl⟩ := mem_hul.1 hz'
    obtain ⟨w, hw, F, G, hF, hG, rfl, rfl⟩ := hY2 y y' hy hy'
    have h := hul_of_skF hB (F := fun z => opair (SetModel.app f (opair (pfst (pfst z)) (F (psnd z))))
      (SetModel.app f' (opair (psnd (pfst z)) (G (psnd z))))) (by prove_sk) hXB hY
        (hX.2.2.1 x x' hx hx') hw
    simpa using h
  · obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
    exact hul_of_skF hB (SkF.app hB hk (SkF.app hB hf .id)) hXB hY hx hy

theorem isElem_hul_singleton (hB : IsAlg B g c) {X y : V} (hX : IsElem B g c X) (hy : y ∈ B) :
    IsElem B g c (hul B g c X (upair y y)) := by
  refine isElem_hul hB hX (fun z hz => ?_) ⟨y, by simp⟩ fun a b ha hb => ⟨y, by simp, fun x => x,
    fun x => x, .id, .id, ?_, ?_⟩ <;> simp_all

theorem isElem_hul_pair (hB : IsAlg B g c) {X Y : V} (hX : IsElem B g c X) (hY : Y ⊆ B)
    (hY0 : ∃ y, y ∈ Y) (hY2 : ∀ y y', y ∈ Y → y' ∈ Y → opair y y' ∈ Y) :
    IsElem B g c (hul B g c X Y) :=
  isElem_hul hB hX hY hY0 fun y y' hy hy' => ⟨_, hY2 y y' hy hy', pfst, psnd,
    SkF.fst hB .id, SkF.snd hB .id, by simp, by simp⟩

variable (B g c) in
/-- The least elementary submodel that contains `S`. -/
noncomputable def Hull (S : V) : V :=
  clo (fun x y => upair (opair x y) (opair x y) ∪ repl (Sk B g c) fun f => SetModel.app f (opair x y)) S

@[defn] protected theorem DT.Hull {b g c s : (Fin n → V) → V} (hb : DT b) (hg : DT g) (hc : DT c)
    (hs : DT s) : DT fun d => Hull (b d) (g d) (c d) (s d) := by unfold SetModel.Hull; prove_def

theorem hull_op : DT fun d : Fin 2 → V => (upair (opair (d 0) (d 1)) (opair (d 0) (d 1)) ∪
    repl (Sk B g c) fun f => SetModel.app f (opair (d 0) (d 1)) : V) := by prove_def

theorem subset_Hull {S : V} : S ⊆ Hull B g c S := subset_clo hull_op

theorem Hull_subset {S M : V} (h : S ⊆ M) (hM : IsElem B g c M) : Hull B g c S ⊆ M :=
  clo_subset hull_op h fun x y hx hy z hz => by
    rcases mem_union.1 hz with hz | hz
    · rw [mem_upair, or_self] at hz; exact hz ▸ hM.2.2.1 x y hx hy
    · obtain ⟨f, hf, rfl⟩ := (mem_repl).1 hz
      exact hM.2.2.2 f hf _ (hM.2.2.1 x y hx hy)

theorem isElem_Hull (hB : IsAlg B g c) {S : V} (hS : S ⊆ B) (h0 : ∃ x, x ∈ S) :
    IsElem B g c (Hull B g c S) := by
  have hBB : IsElem B g c B := ⟨Subset.refl _, ⟨c, hB.const_mem⟩, hB.opair_mem, fun f hf x hx =>
    Sk.app_mem hB hf hx⟩
  have hp : ∀ x y, x ∈ Hull B g c S → y ∈ Hull B g c S → opair x y ∈ Hull B g c S := fun x y hx hy =>
    clo_closed hull_op hx hy _ (mem_union.2 (.inl (by simp)))
  refine ⟨Hull_subset hS hBB, let ⟨x, hx⟩ := h0; ⟨x, subset_Hull x hx⟩, hp, fun f hf x hx => ?_⟩
  -- `f x` is `f' ⟨x, x⟩` for a Skolem function `f'`
  obtain ⟨k, hk, h⟩ := SkF.app hB hf (SkF.fst hB .id)
  have hxB := Hull_subset hS hBB x hx
  have h1 := h _ (hB.opair_mem x x hxB hxB)
  simp only [pfst_opair] at h1
  rw [h1]
  exact clo_closed hull_op hx hx _ (mem_union.2 (.inr ((mem_repl).2 ⟨k, hk, rfl⟩)))

end Sk

/-! ### Rank-initial segments -/

theorem isTrans_mem_Vs {l x y : V} (hl : IsLim l) (h : x ⊆ y) (hy : y ∈ Vs l) : x ∈ Vs l :=
  (mem_Vs hl.1).2 ((isOrd_rk x).mem_of_subset_of_mem hl.1 (rk_mono h) ((mem_Vs hl.1).1 hy))

theorem power_mem_Vs {l x : V} (hl : IsLim l) (hx : x ∈ Vs l) : power x ∈ Vs l := by
  refine (mem_Vs hl.1).2 ((isOrd_rk _).mem_of_subset_of_mem hl.1 (rk_subset (isOrd_rk x).succ fun y hy => ?_)
    (hl.2.2 _ ((mem_Vs hl.1).1 hx)))
  exact ((isOrd_rk y).mem_succ_iff (isOrd_rk x)).2 (rk_mono (mem_power.1 hy))

theorem upair_mem_Vs {l x y : V} (hl : IsLim l) (hx : x ∈ Vs l) (hy : y ∈ Vs l) : upair x y ∈ Vs l := by
  have hx := (mem_Vs hl.1).1 hx
  have hy := (mem_Vs hl.1).1 hy
  have hO := (isOrd_rk x).union (isOrd_rk y)
  have hm : rk x ∪ rk y ∈ l := by
    rcases (isOrd_rk x).mem_or_subset (isOrd_rk y) with h | h
    · rwa [show rk x ∪ rk y = rk y from ext fun z => by
        rw [mem_union]; exact ⟨fun h' => h'.elim (fun h' => (isOrd_rk y).trans h' h) id, .inr⟩]
    · rwa [show rk x ∪ rk y = rk x from ext fun z => by
        rw [mem_union]; exact ⟨fun h' => h'.elim id (h z), .inl⟩]
  refine (mem_Vs hl.1).2 ((isOrd_rk _).mem_of_subset_of_mem hl.1 (rk_subset hO.succ fun z hz => ?_)
    (hl.2.2 _ hm))
  rcases mem_upair.1 hz with rfl | rfl
  · exact ((isOrd_rk _).mem_succ_iff hO).2 fun w hw => mem_union.2 (.inl hw)
  · exact ((isOrd_rk _).mem_succ_iff hO).2 fun w hw => mem_union.2 (.inr hw)

theorem opair_mem_Vs {l x y : V} (hl : IsLim l) (hx : x ∈ Vs l) (hy : y ∈ Vs l) : opair x y ∈ Vs l :=
  upair_mem_Vs hl (upair_mem_Vs hl hx hx) (upair_mem_Vs hl hx hy)

theorem union_mem_Vs {l x y : V} (hl : IsLim l) (hx : x ∈ Vs l) (hy : y ∈ Vs l) : x ∪ y ∈ Vs l := by
  have h := upair_mem_Vs hl hx hy
  rw [show x ∪ y = sUnion (upair x y) from ext fun z => by simp]
  refine (mem_Vs hl.1).2 ((isOrd_rk _).mem_of_subset_of_mem hl.1 (rk_subset (isOrd_rk _) fun z hz => ?_)
    ((mem_Vs hl.1).1 h))
  obtain ⟨w, hw, hz⟩ := mem_sUnion.1 hz
  exact (isOrd_rk _).trans (rk_mem hz) (rk_mem hw)

theorem prod_mem_Vs {l x y : V} (hl : IsLim l) (hx : x ∈ Vs l) (hy : y ∈ Vs l) : prod x y ∈ Vs l := by
  refine isTrans_mem_Vs hl (fun p hp => ?_) (power_mem_Vs hl (power_mem_Vs hl (union_mem_Vs hl hx hy)))
  obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hp
  refine mem_power.2 fun z hz => mem_power.2 fun w hw => mem_union.2 ?_
  rcases mem_upair.1 hz with rfl | rfl <;> rcases mem_upair.1 hw with rfl | rfl <;> tauto

theorem ord_mem_Vs {l α : V} (hl : IsLim l) (hα : α ∈ l) : α ∈ Vs l :=
  (mem_Vs hl.1).2 (by rwa [rk_ord (hl.1.mem hα)])

theorem Vs_mem_Vs {l α : V} (hl : IsLim l) (h : α ∈ l) : Vs α ∈ Vs l :=
  Vs_mono (hl.1.mem h).succ hl.1 (hl.1.1 _ (hl.2.2 _ h)) _ (by
    rw [Vs_succ (hl.1.mem h)]; exact mem_power.2 (Subset.refl _))

theorem empty_mem_lim {l : V} (hl : IsLim l) : ∅ ∈ l := by
  obtain ⟨β, hβ⟩ := hl.2.1
  exact isOrd_empty.mem_of_subset_of_mem hl.1 (fun z hz => (notMem_empty z hz).elim) hβ

end ZF

/-! ### Models of ZFC -/

section ZFC

variable [IsZFC V]

variable {B g c : V}

/-- There are only countably many Skolem functions. -/
theorem sizeLt_Sk {κ : V} (hκ : SmallCard κ) : SizeLt (Sk B g c) κ := by
  have h2 : ∀ x y : V, SizeLt (upair x y) κ := fun x y => by
    rw [show upair x y = upair x x ∪ upair y y from ext fun z => by simp]
    exact hκ.union (hκ.singleton x) (hκ.singleton y)
  exact sizeLt_clo skOp_def hκ (hκ.union (hκ.union (h2 _ _) (h2 _ _)) (hκ.union (h2 _ _) (h2 _ _)))
    fun x y _ _ => hκ.union (h2 _ _) (h2 _ _)

theorem sizeLt_hul {κ X Y : V} (hκ : SmallCard κ) (hX : SizeLt X κ) (hY : SizeLt Y κ) :
    SizeLt (hul B g c X Y) κ :=
  SmallCard.repl (by prove_def) (hκ.prod (sizeLt_Sk hκ) (hκ.prod hX hY))

theorem sizeLt_Hull {κ S : V} (hκ : SmallCard κ) (hS : SizeLt S κ) : SizeLt (Hull B g c S) κ :=
  sizeLt_clo hull_op hκ hS fun _ _ _ _ => hκ.union (hκ.singleton _)
    (SmallCard.repl (by prove_def) (sizeLt_Sk hκ))

/-- The rank-initial segments of limit length are algebras, with any parameter. -/
theorem exists_isAlg {l : V} (hl : IsLim l) : ∃ g, ∀ c, c ∈ Vs l → IsAlg (Vs l) g c := by
  obtain ⟨g, hg⟩ := exists_choice (Vs l)
  have h0 := empty_mem_lim hl
  have hfn : ∀ D, D ∈ power (Vs l) → (sep (app g D) fun _ => D ≠ ∅) ∈ Vs l := fun D hD => by
    by_cases h : D = ∅
    · rw [show sep (app g D) (fun _ => D ≠ ∅) = ∅ from ext fun z => by rw [mem_sep]; simp [h] ]
      exact ord_mem_Vs hl h0
    · rw [show sep (app g D) (fun _ => D ≠ ∅) = app g D from ext fun z => by rw [mem_sep]; simp [h] ]
      exact mem_power.1 hD _ (hg D (mem_power.1 hD) h)
  refine ⟨lam (power (Vs l)) fun D => sep (app g D) fun _ => D ≠ ∅, fun c hc => ?_⟩
  refine ⟨isTrans_Vs hl.1, ord_mem_Vs hl h0, ord_mem_Vs hl (hl.2.2 _ h0), fun x y => opair_mem_Vs hl,
    fun x y => prod_mem_Vs hl, fun x y => isTrans_mem_Vs hl, (isFn_lam _).isFunc fun D hD => ?_,
    fun D hD h => ?_, hc⟩
  · rw [app_lam hD]; exact hfn D hD
  · rw [app_lam (mem_power.2 hD),
      show sep (app g D) (fun _ => D ≠ ∅) = app g D from ext fun z => by rw [mem_sep]; simp [h] ]
    exact hg D hD h

end ZFC

end SetModel
