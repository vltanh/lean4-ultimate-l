module

public import UltimateL.Basic.SetTheory.EndEmbedding

/-!
# Collapses, and recursion along the transitive closure

* `col m x` is the image of `x` under the Mostowski collapse of the set `m`: the set of the `col m y` for
  `y ∈ x ∩ m`. When `m` is extensional, `col m` is an isomorphism of `m` with a transitive set.
* `tc x` is the set of the members of the members … of `x`, and `recT H` the operation defined by
  `recT H x = H x (lam (tc x) (recT H))`.

Both commute with end embeddings. An end embedding `i` of `V` in `U` and an extensional class `M` of `V`
whose image is a set `m` of `U` give an end embedding `col m ∘ i` of `M` in `U` (`EndEmb.colEmb`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### The collapse -/

/-- The value at `x` of the Mostowski collapse of `m`. -/
noncomputable def col (m x : V) : V := recV (fun x g => repl (x ∩ m) (app g)) x

@[defn] protected theorem DT.col {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DT fun c => col (f c) (g c) := by unfold SetModel.col; prove_def

theorem col_eq (m x : V) : col m x = repl (x ∩ m) (col m) := by
  rw [col, recV_eq]
  exact ext fun z => by
    rw [mem_repl, mem_repl]
    exact exists_congr fun y => and_congr_right fun hy => by
      rw [app_lam (mem_inter.1 hy).1]; rfl

theorem mem_col {m x z : V} : z ∈ col m x ↔ ∃ y, y ∈ x ∧ y ∈ m ∧ z = col m y := by
  rw [col_eq, mem_repl]; simp only [mem_inter, and_assoc]

theorem col_mem_col {m x y : V} (h : y ∈ x) (hy : y ∈ m) : col m y ∈ col m x := mem_col.2 ⟨y, h, hy, rfl⟩

/-- Distinct elements of `m` differ on `m`. -/
def IsExt (m : V) : Prop := ∀ x y, x ∈ m → y ∈ m → (∀ z, z ∈ m → (z ∈ x ↔ z ∈ y)) → x = y

omit [IsZFC V] in
@[defn] protected theorem DP.isExt {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsExt (f c) := by
  unfold IsExt; prove_def

theorem IsExt.col_inj {m : V} (hm : IsExt m) {x y : V} (hx : x ∈ m) (hy : y ∈ m) (h : col m x = col m y) :
    x = y := by
  refine mem_induction (P := fun x => ∀ y, x ∈ m → y ∈ m → col m x = col m y → x = y) (by prove_def)
    (fun x ih y hx hy h => hm x y hx hy fun z hz => ⟨fun hzx => ?_, fun hzy => ?_⟩) x y hx hy h
  · obtain ⟨z', h1, h2, h3⟩ := mem_col.1 (h ▸ col_mem_col hzx hz)
    exact ih z hzx z' hz h2 h3 ▸ h1
  · obtain ⟨z', h1, h2, h3⟩ := mem_col.1 (h ▸ col_mem_col hzy hz)
    exact ih z' h1 z h2 hz h3.symm ▸ h1

theorem IsExt.col_mem_iff {m : V} (hm : IsExt m) {x y : V} (hx : x ∈ m) : col m x ∈ col m y ↔ x ∈ y :=
  ⟨fun h => by
    obtain ⟨z, h1, h2, h3⟩ := mem_col.1 h
    exact hm.col_inj hx h2 h3 ▸ h1, fun h => col_mem_col h hx⟩

/-- The collapse is the identity on the transitive part. -/
theorem col_eq_self {m x : V} (hx : IsTrans x) (hxm : x ⊆ m) {y : V} (hy : y ⊆ x) : col m y = y := by
  refine mem_induction (P := fun y => y ⊆ x → col m y = y) (by prove_def) (fun y ih hy => ext fun z => ?_) y hy
  rw [mem_col]
  constructor
  · rintro ⟨w, h1, h2, rfl⟩; rwa [ih w h1 (hx w (hy w h1))]
  · exact fun hz => ⟨z, hz, hxm z (hy z hz), (ih z hz (hx z (hy z hz))).symm⟩

/-- The collapse does not increase ranks. -/
theorem rk_col_subset (m x : V) : rk (col m x) ⊆ rk x := by
  refine mem_induction (P := fun x => rk (col m x) ⊆ rk x) (by prove_def) (fun x ih => ?_) x
  refine rk_subset (isOrd_rk x) fun z hz => ?_
  obtain ⟨y, hy, -, rfl⟩ := mem_col.1 hz
  exact (isOrd_rk _).mem_of_subset_of_mem (isOrd_rk x) (ih y hy) (rk_mem hy)

/-- The collapse depends only on the part of the set below its argument. -/
theorem col_congr {m m' T x : V} (hT : ∀ y, y ∈ T → y ∈ m → ∀ z, z ∈ y → z ∈ m → z ∈ T)
    (h : ∀ z, z ∈ T → (z ∈ m ↔ z ∈ m')) (hT' : ∀ y, y ∈ T → y ∈ m → ∀ z, z ∈ y → z ∈ m' → z ∈ T) (hx : x ∈ T)
    (hxm : x ∈ m) : col m x = col m' x := by
  refine mem_induction (P := fun x => x ∈ T → x ∈ m → col m x = col m' x) (by prove_def)
    (fun x ih hx hxm => ext fun z => ?_) x hx hxm
  rw [mem_col, mem_col]
  constructor
  · rintro ⟨y, h1, h2, rfl⟩
    have hy := hT x hx hxm y h1 h2
    exact ⟨y, h1, (h y hy).1 h2, ih y h1 hy h2⟩
  · rintro ⟨y, h1, h2, rfl⟩
    have hy := hT' x hx hxm y h1 h2
    have hy' := (h y hy).2 h2
    exact ⟨y, h1, hy', (ih y h1 hy hy').symm⟩

/-! ### The transitive closure -/

/-- The proper transitive closure: the members of `x`, their members, and so on. -/
noncomputable def tc (x : V) : V := recV (fun x g => x ∪ bigU x (app g)) x

@[defn] protected theorem DT.tc {f : (Fin n → V) → V} (hf : DT f) : DT fun c => tc (f c) := by
  unfold SetModel.tc; prove_def

theorem mem_tc {x z : V} : z ∈ tc x ↔ z ∈ x ∨ ∃ y, y ∈ x ∧ z ∈ tc y := by
  rw [tc, recV_eq, mem_union, mem_bigU]
  exact or_congr_right (exists_congr fun y => and_congr_right fun hy => by rw [app_lam hy]; rfl)

theorem isTrans_tc (x : V) : IsTrans (tc x) := by
  refine mem_induction (P := fun x => IsTrans (tc x)) (by prove_def) (fun x ih y hy z hz => ?_) x
  rcases mem_tc.1 hy with h | ⟨w, hw, h⟩
  · exact mem_tc.2 (.inr ⟨y, h, mem_tc.2 (.inl hz)⟩)
  · exact mem_tc.2 (.inr ⟨w, hw, ih w hw y h z hz⟩)

theorem subset_tc (x : V) : x ⊆ tc x := fun _ hz => mem_tc.2 (.inl hz)

theorem tc_subset {x t : V} (ht : IsTrans t) (h : x ⊆ t) : tc x ⊆ t := by
  refine mem_induction (P := fun x => x ⊆ t → tc x ⊆ t) (by prove_def) (fun x ih h z hz => ?_) x h
  rcases mem_tc.1 hz with hz | ⟨y, hy, hz⟩
  · exact h z hz
  · exact ih y hy (ht y (h y hy)) z hz

theorem tc_mono {x y : V} (h : y ∈ tc x) : tc y ⊆ tc x := tc_subset (isTrans_tc x) (isTrans_tc x y h)

/-- Induction on the transitive closure. -/
theorem tc_induction {P : V → Prop} (h : ∀ x, (∀ y, y ∈ tc x → P y) → P x) (x : V)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P x := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  refine h x ?_
  refine mem_induction (P := fun x => ∀ y, y ∈ tc x → P y) (by prove_def) (fun x ih y hy => ?_) x
  rcases mem_tc.1 hy with hy | ⟨z, hz, hy⟩
  · exact h y (ih y hy)
  · exact ih z hz y hy

/-! ### Recursion along the transitive closure -/

/-- The set of the pairs of an element of `tc x` and its value. -/
noncomputable def recU (H : V → V → V) (x : V) : V :=
  bigU x (recV fun x g => bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g)))))

/-- The operation defined by recursion along the transitive closure from `H`. -/
noncomputable def recT (H : V → V → V) (x : V) : V := H x (recU H x)

@[defn] protected theorem DT.recU {H : (Fin n → V) → V → V → V} {f : (Fin n → V) → V}
    (hH : DT fun c : Fin (n + 2) → V =>
      H (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (hf : DT f) :
    DT fun c => recU (H c) (f c) := by
  have hH' := @DT.closed₂ _ _ _ H hH
  unfold SetModel.recU; prove_def

@[defn] protected theorem DT.recT {H : (Fin n → V) → V → V → V} {f : (Fin n → V) → V}
    (hH : DT fun c : Fin (n + 2) → V =>
      H (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (hf : DT f) :
    DT fun c => recT (H c) (f c) := by
  have hH' := @DT.closed₂ _ _ _ H hH
  unfold SetModel.recT; prove_def

theorem recU_eq {H : V → V → V} (x : V) (hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def) :
    recU H x = lam (tc x) (recT H) := by
  have hH' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  let K : V → V → V := fun x g =>
    bigU x (app g) ∪ upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g))))
  have hK : DT fun c : Fin 2 → V => K (c 0) (c 1) := by prove_def
  have hK' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => recV K (f c) := fun hf => by prove_def
  have h1 : ∀ x, recV K x = recU H x ∪ upair (opair x (recT H x)) (opair x (recT H x)) := fun x => by
    have h2 : bigU x (app (lam x (recV K))) = recU H x := bigU_congr fun y hy => app_lam hy
    rw [recV_eq x hK]
    dsimp only [K]
    rw [h2]; rfl
  have h3 : ∀ x z, z ∈ recU H x ↔ ∃ y, y ∈ x ∧ (z ∈ recU H y ∨ z = opair y (recT H y)) := fun x z => by
    rw [recU, mem_bigU]
    exact exists_congr fun y => and_congr_right fun _ => by
      rw [show recV (fun x g => bigU x (app g) ∪
        upair (opair x (H x (bigU x (app g)))) (opair x (H x (bigU x (app g))))) y = recV K y from rfl, h1,
        mem_union, mem_upair, or_self]
  refine mem_induction (P := fun x => recU H x = lam (tc x) (recT H)) (by prove_def)
    (fun x ih => ext fun z => ?_) x
  rw [h3, mem_lam]
  constructor
  · rintro ⟨y, hy, h | rfl⟩
    · rw [ih y hy, mem_lam] at h
      obtain ⟨w, hw, rfl⟩ := h
      exact ⟨w, mem_tc.2 (.inr ⟨y, hy, hw⟩), rfl⟩
    · exact ⟨y, mem_tc.2 (.inl hy), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    rcases mem_tc.1 hw with hw | ⟨y, hy, hw⟩
    · exact ⟨w, hw, .inr rfl⟩
    · exact ⟨y, hy, .inl (by rw [ih y hy, mem_lam]; exact ⟨w, hw, rfl⟩)⟩

/-- The equation of a recursion along the transitive closure. -/
theorem recT_eq {H : V → V → V} (x : V) (hH : DT fun c : Fin 2 → V => H (c 0) (c 1) := by prove_def) :
    recT H x = H x (lam (tc x) (recT H)) := by rw [← recU_eq x hH]; rfl

end Defs

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZFC W] [IsZFC U] (e : EndEmb W U)

@[simp] theorem map_col (m x : W) : e (col m x) = col (e m) (e x) :=
  e.map_recV (fun x g _ => by
    rw [e.map_repl (F' := app (e g)) fun w _ => by simp, map_inter]) x

@[simp] theorem map_tc (x : W) : e (tc x) = tc (e x) :=
  e.map_recV (fun x g _ => by rw [map_union, e.map_bigU (F' := app (e g)) fun w _ => by simp]) x

theorem map_recT {H : W → W → W} {H' : U → U → U} (h : ∀ x g, e (H x g) = H' (e x) (e g)) (x : W)
    (hH : DT fun c : Fin 2 → W => H (c 0) (c 1) := by prove_def)
    (hH' : DT fun c : Fin 2 → U => H' (c 0) (c 1) := by prove_def) :
    e (recT H x) = recT H' (e x) := by
  have h1 : ∀ {n : ℕ} {f g : (Fin n → W) → W}, DT f → DT g → DT fun c => H (f c) (g c) :=
    fun hf hg => hH.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  have h2 : ∀ {n : ℕ} {f g : (Fin n → U) → U}, DT f → DT g → DT fun c => H' (f c) (g c) :=
    fun hf hg => hH'.subst (t := ![_, _]) fun i => by fin_cases i <;> assumption
  rw [recT, h, recT]
  congr 1
  refine e.map_bigU fun w _ => e.map_recV (fun x g _ => ?_) w
  have h3 : e (bigU x (app g)) = bigU (e x) (app (e g)) := e.map_bigU fun w _ => by simp
  simp [h, h3]

variable {V : Type u} [L.Structure V] [IsZFC V]

omit [IsZFC V] in
theorem _root_.SetModel.coe_mem_coe {M : L.Substructure V} {x y : M} : (x : V) ∈ (y : V) ↔ x ∈ y := by
  have h := M.subtype.map_rel Rel.mem ![x, y]
  rw [show (M.subtype : M → V) ∘ ![x, y] = ![(x : V), (y : V)] from by
    ext i; fin_cases i <;> rfl] at h
  exact h

/-- The collapse of a class of `V`, given with an end embedding of `V`, when the image of the class is an
extensional set. -/
noncomputable def colEmb (i : EndEmb V U) (M : L.Substructure V) (m : U) (hm : ∀ x, i x ∈ m ↔ x ∈ M)
    (hr : ∀ u, u ∈ m → ∃ x, u = i x) (hext : IsExt m) : EndEmb M U where
  toFun x := col m (i x)
  mem_iff' x y := by
    rw [hext.col_mem_iff ((hm x).2 x.2), i.mem_iff, coe_mem_coe]
  inj x y h := Subtype.ext (i.inj (hext.col_inj ((hm x).2 x.2) ((hm y).2 y.2) h))
  exists_eq' x u hu := by
    obtain ⟨y, -, h2, rfl⟩ := mem_col.1 hu
    obtain ⟨y, rfl⟩ := hr y h2
    exact ⟨⟨y, (hm y).1 h2⟩, rfl⟩

end EndEmb

end SetModel
