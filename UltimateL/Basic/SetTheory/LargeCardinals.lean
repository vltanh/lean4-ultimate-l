module

public import UltimateL.Basic.SetTheory.Satisfaction
public import UltimateL.Basic.SetTheory.UniformRecursion
public import UltimateL.Basic.SetTheory.Magidor
public import UltimateL.Basic.SetTheory.ReflectingExtension

/-!
# Woodin cardinals and extendible cardinals

Both are defined with elementary embeddings between sets, through the satisfaction relation of
`UltimateL.Basic.SetTheory.Satisfaction`.

* `IsSupercompact.isWoodin`: a supercompact cardinal is a Woodin cardinal.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The composition of the function `j` with the finite sequence `s`. -/
noncomputable def cmp (j s : V) : V := lam (dom s) fun i => app j (app s i)

@[defn] protected theorem DT.cmp {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cmp (f c) (g c) := by
  unfold SetModel.cmp; prove_def

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`. -/
def IsElemEmb (j M N : V) : Prop :=
  IsFunc j M N ∧ ∀ c, c ∈ Vs (omega : V) → ∀ s, s ∈ FinSeq M → (s ∈ Sat M c ↔ cmp j s ∈ Sat N c)

@[defn] protected theorem DP.isElemEmb {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsElemEmb (f c) (g c) (h c) := by unfold IsElemEmb; prove_def

/-- `κ` is the critical point of `j`. -/
def IsCrit (j κ : V) : Prop := (∀ α, α ∈ κ → app j α = α) ∧ κ ∈ app j κ

@[defn] protected theorem DP.isCrit {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) :
    DP fun c => IsCrit (f c) (g c) := by unfold IsCrit; prove_def

/-- `δ` is a **Woodin cardinal**: it is inaccessible, and for every `A ⊆ V_δ` there is `κ < δ` that is `l`-strong for `A` for
all `l < δ`. This is witnessed by elementary embeddings `j : V_θ → N` with critical point `κ`, where `N` is transitive,
`κ⁺ ≤ θ < δ`, `l < j(κ)`, `V_l ⊆ N` and `j(A ∩ V_κ) ∩ V_l = A ∩ V_l`. The domain `V_θ` contains the subsets of `V_κ` and the
ordinals below `κ⁺`, so the extender derived from `j` gives an embedding of the universe with the same properties. -/
def IsWoodin (δ : V) : Prop := IsInacc δ ∧ ∀ A, A ⊆ Vs δ → ∃ κ, κ ∈ δ ∧ ∀ l, l ∈ δ → ∃ θ, θ ∈ δ ∧ ¬ θ ≼ᶜ κ ∧
  ∃ N, ∃ j, IsTrans N ∧ IsElemEmb j (Vs θ) N ∧ IsCrit j κ ∧ l ∈ app j κ ∧ Vs l ⊆ N ∧
    app j (A ∩ Vs κ) ∩ Vs l = A ∩ Vs l

@[defn] protected theorem DP.isWoodin {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsWoodin (f c) := by
  unfold IsWoodin; prove_def

/-- `κ` is an **extendible cardinal**: it is regular and uncountable, and for every `l > κ` there is an elementary embedding
`j : V_{l + 1} → V_{j(l) + 1}` with critical point `κ` and `l < j(κ)`. -/
def IsExtendible (κ : V) : Prop := IsReg κ ∧ omega ∈ κ ∧ ∀ l, IsOrd l → κ ∈ l →
  ∃ j, IsElemEmb j (Vs (succ l)) (Vs (succ (app j l))) ∧ IsCrit j κ ∧ l ∈ app j κ

@[defn] protected theorem DP.isExtendible {f : (Fin n → V) → V} (hf : DT f) : DP fun c => IsExtendible (f c) := by
  unfold IsExtendible; prove_def

variable (V) in
/-- There is a proper class of Woodin cardinals. -/
def ManyWoodin : Prop := ∀ α : V, IsOrd α → ∃ δ : V, α ∈ δ ∧ IsWoodin δ

end Defs

@[defnu] protected theorem UP.isNormalMeasure {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g)
    (hh : UT h) : UP fun A c => IsNormalMeasure (f A c) (g A c) (h A c) :=
  UP.congr (by prove_up) fun _ _ => isNormalMeasure_iff

theorem UP.isSupercompact : UP.{u} fun _ (c : Fin 1 → _) => IsSupercompact (c 0) := by
  unfold IsSupercompact; prove_up

theorem UP.isWoodin : UP.{u} fun _ (c : Fin 1 → _) => IsWoodin (c 0) := by
  unfold IsWoodin; prove_up

theorem UP.isExtendible : UP.{u} fun _ (c : Fin 1 → _) => IsExtendible (c 0) := by
  unfold IsExtendible; prove_up

/-- One formula: the predicate is preserved by elementary embeddings. -/
theorem UP.map_iff {n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (h : UP P) {W U : Type u} [L.Structure W]
    [L.Structure U] [IsZF W] [IsZF U] (e : W ↪ₑ[L] U) (c : Fin n → W) :
    P ⟨U⟩ (fun i => e (c i)) ↔ P ⟨W⟩ c := by
  obtain ⟨φ, h⟩ := h
  rw [h, h]
  have := e.map_boundedFormula φ Empty.elim c
  rwa [show e ∘ (Empty.elim : Empty → W) = Empty.elim from funext fun x => x.elim] at this

/-- The levels of the cumulative hierarchy are preserved by full end embeddings. -/
theorem EndEmb.Full.map_Vs {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}
    (he : e.Full) {α : W} (hα : IsOrd α) : e (Vs α) = Vs (e α) := by
  have h1 : ∀ {β : W}, β ∈ succ α → app (e (lam (succ α) Vs)) (e β) = e (Vs β) := fun hβ => by
    rw [← e.map_app, app_lam hβ]
  have hO := hα.succ
  have key : ∀ u : U, u ∈ e (succ α) → app (e (lam (succ α) Vs)) u = Vs u := fun u => by
    refine mem_induction (P := fun u => u ∈ e (succ α) → app (e (lam (succ α) Vs)) u = Vs u) (by prove_def)
      (fun u ih hu => ?_) u
    obtain ⟨β, hβ, rfl⟩ := e.mem_map.1 hu
    rw [h1 hβ, Vs_eq_bigU, Vs_eq_bigU]
    refine e.map_bigU (F' := fun β => power (Vs β)) fun γ hγ => ?_
    have h2 := hO.trans hγ hβ
    rw [he.map_power, ← h1 h2, ih (e γ) (e.mem_iff.2 hγ) (e.mem_iff.2 h2)]
  rw [← h1 (mem_succ.2 (.inr rfl)), key _ (e.mem_iff.2 (mem_succ.2 (.inr rfl)))]

section Supercompact

variable {V : Type u} [L.Structure V] [IsZF V] {δ : V}

theorem Reflection.col_eq_inter (hδ : IsSupercompact δ) (r : Reflection δ) {A : V} (hA : A ⊆ Vs δ) :
    col r.m A = A ∩ Vs (r.m ∩ δ) := ext fun z => by
  have hδO := hδ.1
  have h1 : ∀ y, y ∈ Vs (r.m ∩ δ) → col r.m y = y := fun y hy =>
    r.col_self (isTrans_Vs (hδO.mem r.inter_mem) y hy) hδO
  rw [mem_col, mem_inter]
  constructor
  · rintro ⟨y, hy, hym, rfl⟩
    have h2 : rk y ∈ r.M := Sub.mem_of₁ (F := rk) (F' := rk) (by prove_same) ((r.mem_m y).1 hym)
    have h3 : y ∈ Vs (r.m ∩ δ) := (SetModel.mem_Vs (hδO.mem r.inter_mem)).2
      (mem_inter.2 ⟨(r.mem_m _).2 h2, (SetModel.mem_Vs hδO).1 (hA y hy)⟩)
    rw [h1 y h3]; exact ⟨hy, h3⟩
  · rintro ⟨h2, h3⟩; exact ⟨z, h2, r.Vs_subset z h3, (h1 z h3).symm⟩

/-- The inverse of the collapse, as an elementary embedding of `V_{θ}` in `V_Λ`, where `θ` is the collapse of `Λ`. -/
noncomputable def Reflection.inv (r : Reflection δ) (Λ : V) : V := repl (r.m ∩ Vs Λ) fun y => opair (col r.m y) y

theorem Reflection.isFunc_inv (r : Reflection δ) {Λ : V} (hΛ : IsOrd Λ) (hΛM : Λ ∈ r.M) :
    IsFunc (r.inv Λ) (Vs (col r.m Λ)) (Vs Λ) ∧ ∀ y, y ∈ r.M → y ∈ Vs Λ → app (r.inv Λ) (col r.m y) = y := by
  have hOM : IsOrd (⟨Λ, hΛM⟩ : r.M) := (Sub.iff₁ (P := IsOrd) (P' := IsOrd) (by unfold IsOrd; prove_same) _).2 hΛ
  have hVs : ((Vs (⟨Λ, hΛM⟩ : r.M) : r.M) : V) = Vs Λ := Sub.eq₁ (F := Vs) (F' := Vs) (by prove_same) _
  have h1 : Vs (col r.m Λ) = r.ι (Vs (⟨Λ, hΛM⟩ : r.M)) := (r.ι_full.map_Vs hOM).symm
  have hmem : ∀ p, p ∈ r.inv Λ ↔ ∃ y, y ∈ r.m ∩ Vs Λ ∧ p = opair (col r.m y) y := fun p => mem_repl
  have hext : ∀ {x y : V}, x ∈ r.m → y ∈ r.m → col r.m x = col r.m y → x = y := fun hx hy h => by
    have := r.ι.inj (a₁ := ⟨_, (r.mem_m _).1 hx⟩) (a₂ := ⟨_, (r.mem_m _).1 hy⟩) h
    exact congrArg Subtype.val this
  have h2 : ∀ u, u ∈ Vs (col r.m Λ) ↔ ∃ y, y ∈ r.m ∩ Vs Λ ∧ u = col r.m y := fun u => by
    rw [h1, r.ι.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, mem_inter.2 ⟨(r.mem_m _).2 w.2, by rw [← hVs]; exact SetModel.coe_mem_coe.2 hw⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨hy1, hy2⟩ := mem_inter.1 hy
      exact ⟨⟨y, (r.mem_m _).1 hy1⟩, SetModel.coe_mem_coe.1 (by rw [hVs]; exact hy2), rfl⟩
  have h3 : IsFunc (r.inv Λ) (Vs (col r.m Λ)) (Vs Λ) := by
    refine ⟨fun p hp => ?_, fun u hu => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := (hmem p).1 hp
      exact mem_prod.2 ⟨_, _, (h2 _).2 ⟨y, hy, rfl⟩, (mem_inter.1 hy).2, rfl⟩
    · obtain ⟨y, hy, rfl⟩ := (h2 u).1 hu
      refine ⟨y, (hmem _).2 ⟨y, hy, rfl⟩, fun b hb => ?_⟩
      obtain ⟨y', hy', h⟩ := (hmem _).1 hb
      obtain ⟨h4, rfl⟩ := opair_inj.1 h
      exact (hext (mem_inter.1 hy).1 (mem_inter.1 hy').1 h4).symm
  refine ⟨h3, fun y hy hyΛ => ?_⟩
  have hy' : y ∈ r.m ∩ Vs Λ := mem_inter.2 ⟨(r.mem_m _).2 hy, hyΛ⟩
  exact ((h3.opair_mem_iff ((h2 _).2 ⟨y, hy', rfl⟩)).1 ((hmem _).2 ⟨y, hy', rfl⟩)).symm

theorem Reflection.isElemEmb_inv (hδ : IsSupercompact δ) (r : Reflection δ) {Λ : V} (hΛ : IsOrd Λ) (hΛM : Λ ∈ r.M) :
    IsElemEmb (r.inv Λ) (Vs (col r.m Λ)) (Vs Λ) := by
  obtain ⟨hj, hjc⟩ := r.isFunc_inv hΛ hΛM
  refine ⟨hj, fun c hc s hs => ?_⟩
  have hOM : IsOrd (⟨Λ, hΛM⟩ : r.M) := (Sub.iff₁ (P := IsOrd) (P' := IsOrd) (by unfold IsOrd; prove_same) _).2 hΛ
  have hVs : ((Vs (⟨Λ, hΛM⟩ : r.M) : r.M) : V) = Vs Λ := Sub.eq₁ (F := Vs) (F' := Vs) (by prove_same) _
  have h1 : Vs (col r.m Λ) = r.ι (Vs (⟨Λ, hΛM⟩ : r.M)) := (r.ι_full.map_Vs hOM).symm
  have hωκ : (omega : V) ∈ r.m ∩ δ := mem_inter.2 ⟨(r.mem_m _).2 Sub.omega_mem, hδ.2.1⟩
  have hκO := hδ.1.mem r.inter_mem
  -- the code and the sequence come from the submodel
  rw [← r.ι.map_Vs_omega] at hc
  obtain ⟨c, hc', rfl⟩ := r.ι.mem_map.1 hc
  rw [h1, ← r.ι.map_FinSeq] at hs
  obtain ⟨s, hs', rfl⟩ := r.ι.mem_map.1 hs
  have hcV : (c : V) ∈ Vs (omega : V) := by
    rw [← show ((Vs omega : r.M) : V) = Vs omega from
      (Sub.eq₁ (F := Vs) (F' := Vs) (by prove_same) _).trans (congrArg Vs (Sub.eq₁ (F := fun _ => omega)
        (F' := fun _ => omega) (by prove_same) (∅ : r.M)))]
    exact SetModel.coe_mem_coe.2 hc'
  have hcc : r.ι c = c := r.col_self (fun z hz => Vs_mono isOrd_omega hκO (hκO.1 _ hωκ) z
    (isTrans_Vs isOrd_omega _ hcV z hz)) hδ.1
  have hsat : ((Sat (Vs (⟨Λ, hΛM⟩ : r.M)) c : r.M) : V) = Sat (Vs Λ) c := by
    have := ((by prove_up : UP.{u} fun _ (v : Fin 3 → _) => v 0 = Sat (v 1) (v 2))).map_iff (Sub.inc r.M)
      ![Sat (Vs (⟨Λ, hΛM⟩ : r.M)) c, Vs (⟨Λ, hΛM⟩ : r.M), c]
    rw [← hVs]; exact this.2 rfl
  have hseq : ((FinSeq (Vs (⟨Λ, hΛM⟩ : r.M)) : r.M) : V) = FinSeq (Vs Λ) := by
    have := ((by prove_up : UP.{u} fun _ (v : Fin 2 → _) => v 0 = FinSeq (v 1))).map_iff (Sub.inc r.M)
      ![FinSeq (Vs (⟨Λ, hΛM⟩ : r.M)), Vs (⟨Λ, hΛM⟩ : r.M)]
    rw [← hVs]; exact this.2 rfl
  have hsV : (s : V) ∈ FinSeq (Vs Λ) := by rw [← hseq]; exact SetModel.coe_mem_coe.2 hs'
  -- the composition gives the sequence back
  have hcmp : cmp (r.inv Λ) (r.ι s) = s := by
    obtain ⟨n, hn, hsn⟩ := mem_FinSeq.1 hs'
    have hωM : ((omega : r.M) : V) = omega :=
      ((by prove_same : DT2 (fun _ : Fin 0 → r.M => (omega : r.M)) fun _ : Fin 0 → V => (omega : V)).map (Sub.inc r.M) ![]).symm
    have hnV : (n : V) ∈ (omega : V) := by rw [← hωM]; exact SetModel.coe_mem_coe.2 hn
    have hself : ∀ i, i ∈ succ (n : V) → col r.m i = i := fun i hi => r.col_self (fun z hz => by
      have hiω := isOrd_omega.1 _ (succ_mem_omega hnV) i hi
      have hzκ := hκO.1 _ hωκ z (isOrd_omega.1 i hiω z hz)
      rw [SetModel.mem_Vs hκO, rk_ord (hκO.mem hzκ)]; exact hzκ) hδ.1
    have hsV' : IsFunc (s : V) n (Vs Λ) := by
      rw [← hVs]
      exact (Sub.iff₃ (P := IsFunc) (P' := IsFunc) (by unfold IsFunc prod opair; prove_same) s n _).1 hsn
    have hιs : IsFunc (r.ι s) n (r.ι (Vs (⟨Λ, hΛM⟩ : r.M))) := by
      have := r.ι.isFunc_iff.2 hsn
      rwa [show r.ι n = n from hself n (mem_succ.2 (.inr rfl))] at this
    refine IsFn.ext (x := (n : V)) ?_ hsV'.isFn fun i hi => ?_
    · rw [cmp, hιs.dom_eq]; exact isFn_lam _
    · rw [cmp, hιs.dom_eq, app_lam hi]
      have hiM : i ∈ r.M := Sub.nat_mem (isOrd_omega.1 _ hnV i hi) r.mem_m
      have h2 : r.ι ⟨i, hiM⟩ = i := hself i (mem_succ.2 (.inl hi))
      have h3 : ((app s ⟨i, hiM⟩ : r.M) : V) = app (s : V) i := Sub.eq₂ (F := app) (F' := app) (by
        unfold app ran opair; prove_same) s ⟨i, hiM⟩
      have h4 : app (r.ι s) i = r.ι (app s ⟨i, hiM⟩) := by rw [r.ι.map_app, h2]
      rw [h4, r.ι_apply, hjc _ (app s ⟨i, hiM⟩).2 (by rw [h3]; exact hsV'.app_mem hi), h3]
  rw [h1, ← r.ι.map_Sat, r.ι.mem_iff, hcmp, hcc, ← hsat, SetModel.coe_mem_coe]

end Supercompact

section ZFC

variable {V : Type u} [L.Structure V] [IsZFC V] {δ : V}

/-- A supercompact cardinal is a Woodin cardinal, when there is a stage that reflects all formulas. -/
theorem IsSupercompact.isWoodin_of_reflects (hδ : IsSupercompact δ) {Θ Λ : V} (hΘ : IsLim Θ)
    (hr : ∀ (n : ℕ) (φ : L.BoundedFormula Empty n), Reflects φ Θ) (hΛ : Λ ∈ Θ) (hc : ¬ Λ ≼ᶜ δ) : IsWoodin δ := by
  refine ⟨hδ.isInacc, fun A hA => ?_⟩
  have hδO := hδ.1
  have hΛO := hΘ.1.mem hΛ
  have hδΛ : δ ∈ Λ := (hδO.mem_or_subset hΛO).resolve_right fun h => hc (leC_of_subset h)
  have hδΘ := hΘ.1.trans hδΛ hΛ
  have hAΛ : A ∈ Vs Λ := Vs_mono hδO.succ hΛO (fun z hz => by
    rcases mem_succ.1 hz with h | rfl
    · exact hΛO.trans h hδΛ
    · exact hδΛ) A (by rw [Vs_succ hδO]; exact mem_power.2 hA)
  obtain ⟨l, g, hl, -, hB⟩ := exists_isAlg_mem (Vs Θ)
  obtain ⟨r, hr'⟩ := hδ.exists_reflection hB hΘ .const hr hδΘ
    (opair_mem_Vs hΘ (Vs_mono hΛO hΘ.1 (hΘ.1.1 Λ hΛ) A hAΛ) (ord_mem_Vs hΘ hΛ))
  have hAM : A ∈ r.M := by
    have := Sub.mem_of₁ (F := pfst) (F' := pfst) (by unfold pfst opair; prove_same) hr'
    rwa [pfst_opair] at this
  have hΛM : Λ ∈ r.M := by
    have := Sub.mem_of₁ (F := psnd) (F' := psnd) (by unfold psnd opair; prove_same) hr'
    rwa [psnd_opair] at this
  obtain ⟨hj, hjc⟩ := r.isFunc_inv hΛO hΛM
  have hκO := hδO.mem r.inter_mem
  have hself : ∀ α, α ∈ r.m ∩ δ → col r.m α = α := fun α hα => r.col_self (fun z hz => by
    have hzκ := hκO.1 _ hα z hz
    rw [SetModel.mem_Vs hκO, rk_ord (hκO.mem hzκ)]; exact hzκ) hδO
  have hordV : ∀ {α β : V}, IsOrd β → α ∈ β → α ∈ Vs β := fun hβ h => by
    rw [SetModel.mem_Vs hβ, rk_ord (hβ.mem h)]; exact h
  refine ⟨r.m ∩ δ, r.inter_mem, fun l hl => ⟨col r.m Λ, ?_, ?_, Vs Λ, r.inv Λ, isTrans_Vs hΛO,
    r.isElemEmb_inv hδ hΛO hΛM, ⟨fun α hα => ?_, ?_⟩, ?_, ?_, ?_⟩⟩
  · have h1 := r.mem_Vs ⟨Λ, hΛM⟩
    have h2 : IsOrd (r.ι ⟨Λ, hΛM⟩) := r.ι.isOrd_iff.2
      ((Sub.iff₁ (P := IsOrd) (P' := IsOrd) (by unfold IsOrd; prove_same) _).2 hΛO)
    have h3 := (SetModel.mem_Vs hδO).1 h1
    rwa [show col r.m Λ = r.ι ⟨Λ, hΛM⟩ from rfl, rk_ord h2] at h3
  · rw [← r.col_δ hδO]
    refine fun h => hc ?_
    exact (Sub.iff₂ (P := LeC) (P' := LeC) (by unfold LeC IsInj IsFunc app ran prod opair; prove_same)
      ⟨Λ, hΛM⟩ ⟨δ, r.δ_mem⟩).1 ((r.ι_full.leC_iff (x := ⟨Λ, hΛM⟩) (y := ⟨δ, r.δ_mem⟩)).1 h)
  · obtain ⟨h1, h2⟩ := mem_inter.1 hα
    have := hjc α ((r.mem_m _).1 h1) (hordV hΛO (hΛO.trans h2 hδΛ))
    rwa [hself α hα] at this
  · have := hjc δ r.δ_mem (hordV hΛO hδΛ)
    rw [r.col_δ hδO] at this
    rw [this]; exact r.inter_mem
  · have := hjc δ r.δ_mem (hordV hΛO hδΛ)
    rw [r.col_δ hδO] at this
    rw [this]; exact hl
  · exact Vs_mono (hδO.mem hl) hΛO (hΛO.1 l (hΛO.trans hl hδΛ))
  · have := hjc A hAM hAΛ
    rw [r.col_eq_inter hδ hA] at this
    rw [this]

/-- **A supercompact cardinal is a Woodin cardinal.** -/
theorem IsSupercompact.isWoodin [Countable V] (hδ : IsSupercompact δ) : IsWoodin δ := by
  obtain ⟨Λ, hΛO, hΛ⟩ := exists_hartogs δ
  have hc : ¬ Λ ≼ᶜ δ := fun h => mem_irrefl Λ ((hΛ Λ).2 ⟨hΛO.1, h⟩)
  obtain ⟨W, _, _, _, e, Θ, hΘ, hΛΘ, -, hr⟩ := exists_reflecting_extension hδ.isInacc.1 Λ
  refine (UP.isWoodin.map_iff e ![δ]).1 ?_
  refine IsSupercompact.isWoodin_of_reflects (Λ := e Λ) ((UP.isSupercompact.map_iff e ![δ]).2 hδ) hΘ hr ?_ ?_
  · have h1 : IsOrd (e Λ) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) e ![Λ]).2 hΛO.1
    have h2 := (mem_Vs hΘ.1).1 hΛΘ
    rwa [rk_ord h1] at h2
  · exact fun h => hc ((UP.map_iff (P := fun _ c => c 0 ≼ᶜ c 1) (by prove_up) e ![Λ, δ]).1 h)

end ZFC

end SetModel
