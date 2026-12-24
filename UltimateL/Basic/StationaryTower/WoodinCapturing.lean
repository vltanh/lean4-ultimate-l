module

public import UltimateL.Basic.SetTheory.WoodinEmbeddings
public import UltimateL.Basic.StationaryTower.EndExtension
public import UltimateL.Basic.Forcing.Distributive
public import UltimateL.Basic.UniversallyBaire.Trees

/-!
# Capturing predense sets of the countable tower at a Woodin cardinal

Let `δ` be a Woodin cardinal and let `A_n`, for `n ∈ ω`, be predense sets of the countable tower `ℚ_{<δ}`. Below every condition `p` there is
a condition `q` whose elements capture an element of every `A_n`: for `x ∈ q` there is `b ∈ A_n ∩ x` with `x ∩ ⋃ b ∈ b`
(`HasStrongEmb.exists_capturing`).

The proof is Woodin's. Let `κ < δ` be strong for a code `D` of the sequence. A countable set `M ⊆ V_{κ+1}` is *good* when it has a countable
end-extension that captures an element of `A_n ∩ V_κ`. The good sets contain the closure points of a function (`exists_good`): otherwise the bad
sets form a condition of the tower, which is compatible with some `b ∈ A_n`. An embedding that is strong enough for `b` maps a bad set to a good one.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Good

variable {V : Type u} [L.Structure V] [IsZT V] {m : ℕ}

/-- The set enumerated by `s : ω → V_κ` shows that `M` is good, for the code `D` and the index `n`: it is closed under pairs, and the set of the values of the functions in `M` on it
captures some `b` with `(n, b) ∈ D` and has no element in `v(α)`, for `α ∈ M`, that is not in `M`. -/
def GoodW (v D n M s : V) : Prop :=
  (∀ k, k ∈ (omega : V) → ∀ k', k' ∈ (omega : V) → ∃ i, i ∈ (omega : V) ∧ app s i = opair (app s k) (app s k')) ∧
  (∃ i, i ∈ (omega : V) ∧ opair n (app s i) ∈ D ∧ ∃ y, y ∈ app s i ∧ ∀ z, z ∈ sUnion (app s i) →
    (z ∈ y ↔ ∃ f, f ∈ M ∧ ∃ k, k ∈ (omega : V) ∧ z = app f (app s k))) ∧
  ∀ α, α ∈ M → ∀ z, z ∈ app v α → (∃ f, f ∈ M ∧ ∃ k, k ∈ (omega : V) ∧ z = app f (app s k)) → z ∈ M

/-- `M` is good. -/
def GoodM (W v D n M : V) : Prop := ∃ s, IsFunc s omega W ∧ GoodW v D n M s

@[defn] protected theorem DP.goodM {f g h k l : (Fin m → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) (hl : DT l) :
    DP fun c => GoodM (f c) (g c) (h c) (k c) (l c) := by unfold GoodM GoodW; prove_def

theorem EndEmb.goodW_iff {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZT W] [IsZT U] (e : EndEmb W U) {v D n M s : W} :
    GoodW (e v) (e D) (e n) (e M) (e s) ↔ GoodW v D n M s := by
  unfold GoodW
  simp only [← e.map_omega, ← e.map_app, ← e.map_opair, ← e.map_sUnion, e.forall_mem, e.exists_mem, e.mem_iff, e.eq_iff]

end Good

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- If the countable subsets of `T` with the property `P` do not form a stationary set with union `T`, a function on the finite subsets of `T` has no closure point
among them. -/
theorem exists_avoid_countable {T : V} (P : V → Prop) (hP : DP fun c : Fin 1 → V => P (c 0))
    (h : ¬ (IsStat (sep (power T) fun x => x ≼ᶜ omega ∧ P x) ∧ sUnion (sep (power T) fun x => x ≼ᶜ omega ∧ P x) = T)) :
    ∃ E, IsFunc E (fins T) (fins T) ∧ ∀ x, x ⊆ T → x ≼ᶜ omega → P x → ¬ ClosedUnder E x := by
  have hP' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hP hf
  let a : V := sep (power T) fun x => x ≼ᶜ omega
  have ha : ∀ x, x ∈ a ↔ x ⊆ T ∧ x ≼ᶜ omega := fun x => by rw [mem_sep, mem_power]
  have hU : sUnion a = T := ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨x, hx, hz⟩; exact ((ha x).1 hx).1 z hz
    · exact fun hz => ⟨upair z z, (ha _).2 ⟨fun w hw => by
        rw [mem_upair, or_self] at hw; exact hw ▸ hz, fins_leC_omega (singleton_mem_fins hz)⟩, by simp⟩
  have h1 : sep a P = sep (power T) fun x => x ≼ᶜ omega ∧ P x := ext fun x => by
    rw [mem_sep, ha, mem_sep, mem_power, and_assoc]
  obtain ⟨E, hE, h2⟩ := exists_avoid (a := a) hP (by rwa [h1, hU])
  rw [hU] at hE
  exact ⟨E, hE, fun x hx hxω => h2 x ((ha x).2 ⟨hx, hxω⟩)⟩

/-! ### Capturing countably many predense sets -/

/-- `X` captures an element of the `n`-th set coded by `D`. -/
def CapturesD (D n X : V) : Prop := ∃ b, b ∈ X ∧ opair n b ∈ D ∧ X ∩ sUnion b ∈ b

@[defn] protected theorem DP.capturesD {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => CapturesD (f c) (g c) (h c) := by unfold CapturesD; prove_def

section Step

variable {κ D Λ g c X ω₁ σ u t : V}

/-- The parameters that an elementary submodel must contain: `σ` is the successor of the rank on `V_κ`, `u` adds a point to a finite
subset of `V_{κ+1}`, and `t` is the successor on `ω`. -/
structure Tools (κ X σ u t : V) : Prop where
  empty : ∅ ∈ X
  Vs_mem : Vs κ ∈ X
  σ_mem : σ ∈ X
  σ_app : ∀ z, z ∈ Vs κ → app σ z = succ (rk z)
  u_mem : u ∈ X
  u_app : ∀ s x, s ∈ fins (Vs (succ κ)) → x ∈ Vs (succ κ) → app u (opair s x) = s ∪ upair x x
  t_mem : t ∈ X
  t_app : ∀ k, k ∈ (omega : V) → app t k = succ k

namespace Tools

variable (h : Tools κ X σ u t) (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X)
include h hΛ hB hX

theorem omega_sub : omega ⊆ X := fun k hk =>
  omega_induction (P := fun k => k ∈ X) (by prove_def) h.empty (fun k hk ih => by
    rw [← h.t_app k hk]; exact (isElem_iff.1 hX).app_mem hΛ hB h.t_mem ih) hk

theorem fins_mem {Y s : V} (hY : Y ⊆ X) (hYT : Y ⊆ Vs (succ κ)) (hs : s ∈ fins Y) : s ∈ X :=
  fins_induction (P := fun s => s ∈ X) h.empty (fun s x hs hx ih => by
    rw [← h.u_app s x (fins_mono hYT s hs) (hYT x hx)]
    exact (isElem_iff.1 hX).app_mem hΛ hB h.u_mem (hX.2.2.1 _ _ ih (hY x hx))) hs

theorem mem_Vs_dl (hκ : IsLim κ) {b : V} (hb : b ∈ X) (hbκ : b ∈ Vs κ) : b ∈ Vs (dl κ X) := by
  have h1 : succ (rk b) ∈ X := by rw [← h.σ_app b hbκ]; exact (isElem_iff.1 hX).app_mem hΛ hB h.σ_mem hb
  exact (mem_Vs (isOrd_dl hκ.1 X)).2 (mem_sUnion.2 ⟨succ (rk b), mem_inter.2 ⟨h1, hκ.2.2 _ ((mem_Vs hκ.1).1 hbκ)⟩, by simp⟩)

/-- An end-extension captures what the submodel captures. -/
theorem capturesD_mono (hκ : IsLim κ) {Y n : V} (hY : EndExt κ Y X) (hn : CapturesD (D ∩ Vs κ) n X) : CapturesD (D ∩ Vs κ) n Y := by
  obtain ⟨b, hb, hbD, hbX⟩ := hn
  have hbκ := ((isTrans_Vs hκ.1).of_opair_mem (mem_inter.1 hbD).2).2
  exact ⟨b, hY.1 b hb, hbD, by rwa [hY.inter_sUnion hκ.1 (h.mem_Vs_dl hΛ hB hX hκ hb hbκ)]⟩

end Tools

end Step

/-- The set of the countable `x ⊆ V_κ` with `x ∩ ⋃ p ∈ p` that capture an element of every set coded by `D`. -/
noncomputable def capQ (κ D p : V) : V := sep (power (Vs κ)) fun x => x ≼ᶜ omega ∧ x ∩ sUnion p ∈ p ∧
  ∀ n, n ∈ (omega : V) → CapturesD D n x

theorem mem_capQ {κ D p x : V} : x ∈ capQ κ D p ↔ x ⊆ Vs κ ∧ x ≼ᶜ omega ∧ x ∩ sUnion p ∈ p ∧ ∀ n, n ∈ (omega : V) → CapturesD D n x := by
  rw [capQ, mem_sep, mem_power]

end ZF

section ZFC

variable [IsZFC V]

/-- The closure points of a function are good, if `κ` is strong for the code `D` below the inaccessible cardinal `δ`. -/
theorem exists_good {δ κ D A n : V} (hδ : IsInacc δ) (hκδ : κ ∈ δ) (hκ : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb D κ l μ N j)
    (hn : n ∈ (omega : V)) (hA : Predense (condQ δ) A) (hD : ∀ b, b ∈ A → opair n b ∈ D) :
    ∃ E, IsFunc E (fins (Vs (succ κ))) (fins (Vs (succ κ))) ∧ ∀ x, x ⊆ Vs (succ κ) → x ≼ᶜ omega → ClosedUnder E x →
      GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x := by
  have hδl : IsLim δ := hδ.1.1
  have hδO := hδl.1
  have hκO := hδO.mem hκδ
  obtain ⟨_, _, _, h₀⟩ := hκ ∅ (empty_mem_lim hδl)
  have hκl := h₀.lim
  have hVκ : Vs (succ κ) = power (Vs κ) := Vs_succ hκO
  suffices h : ¬ (IsStat (sep (power (Vs (succ κ))) fun x => x ≼ᶜ omega ∧ ¬ GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x) ∧
      sUnion (sep (power (Vs (succ κ))) fun x => x ≼ᶜ omega ∧ ¬ GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x) = Vs (succ κ)) by
    obtain ⟨E, hE, h1⟩ := exists_avoid_countable (fun x => ¬ GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x) (by prove_def) h
    exact ⟨E, hE, fun x hx hxω hcl => by_contra fun hb => h1 x hx hxω hb hcl⟩
  rintro ⟨hst, hU⟩
  set a := sep (power (Vs (succ κ))) fun x => x ≼ᶜ omega ∧ ¬ GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x with ha
  have hmem : ∀ x, x ∈ a ↔ x ⊆ Vs (succ κ) ∧ x ≼ᶜ omega ∧ ¬ GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x := fun x => by
    rw [ha, mem_sep, mem_power]
  have haQ : a ∈ condQ δ := mem_condQ.2 ⟨isTrans_mem_Vs hδl (fun x hx => mem_power.2 ((hmem x).1 hx).1)
    (power_mem_Vs hδl (Vs_mem_Vs hδl (hδl.2.2 _ hκδ))), hst, fun x hx => ((hmem x).1 hx).2.1⟩
  obtain ⟨b, hbA, d, hd, hda, hdb⟩ := hA.2 a haQ
  obtain ⟨hdV, hdst, hdω⟩ := mem_condQ.1 hd
  have hbV := (mem_condQ.1 (hA.1 b hbA)).1
  -- a strong embedding
  have hωδ : omega ∈ δ := hδ.2.1
  obtain ⟨l₁, hl₁δ, hl₁, hαl₁, -⟩ := hδ.smallCard.exists_isLim (hδO.union_mem ((mem_Vs hδO).1 hbV) hωδ)
  have hbl : b ∈ Vs l₁ := (mem_Vs hl₁.1).2 ((isOrd_rk b).mem_of_subset_of_mem hl₁.1 (fun z hz => mem_union.2 (.inl hz)) hαl₁)
  have hωl : omega ∈ l₁ := isOrd_omega.mem_of_subset_of_mem hl₁.1 (fun z hz => mem_union.2 (.inr hz)) hαl₁
  obtain ⟨l, hlδ, hl, hl₁l, -⟩ := hδ.smallCard.exists_isLim hl₁δ
  obtain ⟨μ, N, j, hj⟩ := hκ l hlδ
  have hVl₁ : Vs l₁ ⊆ Vs l := Vs_mono hl₁.1 hl.1 (hl.1.1 _ hl₁l)
  have := hj.isZT
  have := hj.isZT'
  have hM := hj.isTrans_Vs
  have hμl := hj.card.1.1
  have hωκ := hj.omega_mem
  -- a countable elementary submodel
  let i₀ : V := lam (Vs κ) fun x => x
  let c : V := opair j (opair b i₀)
  obtain ⟨Λ, g, hΛ, hcΛ, hB⟩ := exists_isAlg_mem (opair c d)
  have hcΛ' : c ∈ Vs Λ := by simpa using hB.pfst_mem hcΛ
  have hdΛ : d ∈ Vs Λ := by simpa using hB.psnd_mem hcΛ
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  obtain ⟨N₀, hN₀, hcN, hNω, hNd⟩ := hdst.exists_isElem hB hω₁.smallCard (fun x hx => hω₁.sizeLt_iff.2 (hdω x hx))
    (hB.trans _ (sUnion_mem_Vs hΛ hdΛ)) (S := upair c c) (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hcΛ')
    ⟨c, by simp⟩ (fins_leC_omega (singleton_mem_fins (X := upair c c) (by simp)))
  have hNsk := isElem_iff.1 hN₀
  have hcN : c ∈ N₀ := hcN c (by simp)
  have hjN : j ∈ N₀ := by simpa [c] using hNsk.fst hB hcN
  have hbiN : opair b i₀ ∈ N₀ := by simpa [c] using hNsk.snd hB hcN
  have hbN : b ∈ N₀ := by simpa using hNsk.fst hB hbiN
  have hiN : i₀ ∈ N₀ := by simpa using hNsk.snd hB hbiN
  have hNa : N₀ ∩ Vs (succ κ) ∈ a := by
    have := hda.2 _ hNd
    rw [hU] at this
    rwa [show N₀ ∩ sUnion d ∩ Vs (succ κ) = N₀ ∩ Vs (succ κ) from ext fun z => by
      simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hda.1 z (hU ▸ h.2)⟩, h.2⟩⟩] at this
  have hNb : N₀ ∩ sUnion b ∈ b := by
    have := hdb.2 _ hNd
    rwa [show N₀ ∩ sUnion d ∩ sUnion b = N₀ ∩ sUnion b from ext fun z => by
      simp only [mem_inter]; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hdb.1 z h.2⟩, h.2⟩⟩] at this
  set M := N₀ ∩ Vs (succ κ) with hMdef
  obtain ⟨hMT, hMω, hbad⟩ := (hmem M).1 hNa
  -- the enumeration of the trace on `V_{l₁}`
  obtain ⟨s, hs, hs1, hs2⟩ := exists_enum_omega (x := N₀ ∩ Vs l₁) b (hω₁.sizeLt_iff.1 (SmallCard.subset (fun z hz => (mem_inter.1 hz).1) hNω))
  have hbZ : b ∈ N₀ ∩ Vs l₁ := mem_inter.2 ⟨hbN, hbl⟩
  have hsZ : ∀ k, k ∈ (omega : V) → app s k ∈ N₀ ∩ Vs l₁ := fun k hk => (hs1 k hk).elim id fun h => h ▸ hbZ
  -- the parameters belong to `V_μ`
  have hTμ : Vs (succ κ) ∈ Vs μ := Vs_mem_Vs hμl (hμl.2.2 _ hj.κ_mem)
  have hWμ := hj.Vsκ_mem
  have hvμ := hj.lam_Vs_mem
  have hDμ : D ∩ Vs κ ∈ Vs μ := hj.mem_of_subset fun z hz => (mem_inter.1 hz).2
  have hnκ : n ∈ Vs κ := ord_mem_Vs hκl (hκO.trans hn hωκ)
  have hMμ : M ∈ Vs μ := isTrans_mem_Vs hμl hMT hTμ
  have hωμ : omega ∈ Vs μ := ord_mem_Vs hμl hj.card.2.1
  have hiκ : i₀ ⊆ Vs κ := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := (mem_lam).1 hp
    exact opair_mem_Vs hκl hx hx
  have hiμ := hj.mem_of_subset hiκ
  have hiM : i₀ ∈ M := mem_inter.2 ⟨hiN, by rw [hVκ]; exact mem_power.2 hiκ⟩
  -- the image of `M` is its pointwise image
  have hjM : ∀ y, y ∈ app j M ↔ ∃ x, x ∈ M ∧ y = app j x := by
    obtain ⟨r, hr, hr1, hr2⟩ := exists_enum_omega (x := M) i₀ hMω
    have hrM : IsFunc r omega M := hr.isFunc fun k hk => (hr1 k hk).elim id fun h => h ▸ hiM
    have hrμ : r ∈ Vs μ := isTrans_mem_Vs hμl hrM.1 (prod_mem_Vs hμl hωμ hMμ)
    exact fun y => hj.emb.mem_app_iff hM hj.trans hrμ hrM (fun x hx => let ⟨k, hk, h⟩ := hr2 x hx; ⟨k, hk, h.symm⟩) hMμ hωμ
      (fun ξ hξ => hj.app_eq_self (ord_mem_Vs hκl (hκO.trans hξ hωκ))) (hj.emb.map_omega hM hj.trans).2
  have hjN' : ∀ f, f ∈ app j M → f ∈ N₀ := fun f hf => by
    obtain ⟨x, hx, rfl⟩ := (hjM f).1 hf
    exact hNsk.app_mem hΛ hB hjN (mem_inter.1 hx).1
  have hji : ∀ x, x ∈ app j (Vs κ) → app (app j i₀) x = x := by
    have key : ∀ {M : V} (hM : IsTrans M) [IsZT (setSub M)] (c : Fin 2 → setSub M),
        (∀ x, x ∈ c 0 → app (c 1) x = x) ↔ ∀ x, x ∈ (c 0 : V) → app (c 1 : V) x = x := fun {M} hM _ c => by
      refine Iff.trans ?_ ((setEmb hM).forall_mem (x := c 0) (P := fun x => app (c 1 : V) x = x)).symm
      refine forall_congr' fun x => imp_congr_right fun _ => ?_
      rw [← (setEmb hM).eq_iff, (setEmb hM).map_app]; rfl
    exact (hj.emb.iff_of (P := fun c : Fin 2 → V => ∀ x, x ∈ c 0 → app (c 1) x = x) (PM := fun c => ∀ x, x ∈ c 0 → app (c 1) x = x)
      (PN := fun c => ∀ x, x ∈ c 0 → app (c 1) x = x) (by unfold app ran; prove_same) (key hM) (key hj.trans) ![Vs κ, i₀]
      (by simp [Fin.forall_fin_two, hWμ, hiμ])).2 fun x hx => app_lam hx
  -- the image of `M` is good in `N`
  have hsub : N₀ ∩ Vs l₁ ⊆ app j (Vs κ) := fun z hz => hj.Vs_sub z (hVl₁ z (mem_inter.1 hz).2)
  have hsF : IsFunc s omega (N₀ ∩ Vs l₁) := hs.isFunc hsZ
  have hsN : s ∈ N := by
    refine hj.trans _ (hj.emb.func.app_mem hWμ) s (hj.Vs_sub s (isTrans_mem_Vs hl (fun p hp => ?_) (Vs_mem_Vs hl hl₁l)))
    obtain ⟨k, z, hk, hz, rfl⟩ := mem_prod.1 (hsF.1 p hp)
    exact opair_mem_Vs hl₁ (ord_mem_Vs hl₁ (hl₁.1.trans hk hωl)) (mem_inter.1 hz).2
  have hval : ∀ z, (∃ f, f ∈ app j M ∧ ∃ k, k ∈ (omega : V) ∧ z = app f (app s k)) → z ∈ N₀ := by
    rintro z ⟨f, hf, k, hk, rfl⟩
    exact hNsk.app_mem hΛ hB (hjN' f hf) (mem_inter.1 (hsZ k hk)).1
  have hgood : GoodW (app j (lam κ Vs)) (app j (D ∩ Vs κ)) (app j n) (app j M) s := by
    refine ⟨fun k hk k' hk' => ?_, ?_, fun α hα z hz h => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_inter.1 (hsZ k hk)
      obtain ⟨h3, h4⟩ := mem_inter.1 (hsZ k' hk')
      exact hs2 _ (mem_inter.2 ⟨hN₀.2.2.1 _ _ h1 h3, opair_mem_Vs hl₁ h2 h4⟩)
    · obtain ⟨i, hi, hib⟩ := hs2 b hbZ
      refine ⟨i, hi, ?_, ?_⟩
      · rw [hib, hj.app_eq_self hnκ]
        have h1 : opair n b ∈ D ∩ Vs l := mem_inter.2 ⟨hD b hbA, hVl₁ _ (opair_mem_Vs hl₁ (ord_mem_Vs hl₁ (hl₁.1.trans hn hωl)) hbl)⟩
        rw [← hj.agree] at h1
        exact (mem_inter.1 h1).1
      · rw [hib]
        refine ⟨_, hNb, fun z hz => ⟨fun h => ?_, fun h => mem_inter.2 ⟨hval z h, hz⟩⟩⟩
        obtain ⟨y, hy, hzy⟩ := mem_sUnion.1 hz
        have hzl := SetModel.isTrans_Vs hl₁.1 y (SetModel.isTrans_Vs hl₁.1 b hbl y hy) z hzy
        obtain ⟨k, hk, hkz⟩ := hs2 z (mem_inter.2 ⟨(mem_inter.1 h).1, hzl⟩)
        exact ⟨app j i₀, (hjM _).2 ⟨i₀, hiM, rfl⟩, k, hk, by
          rw [hkz, hji z (hsub z (mem_inter.2 ⟨(mem_inter.1 h).1, hzl⟩))]⟩
    · obtain ⟨β, hβ, rfl⟩ := (hjM α).1 hα
      rw [← (hj.emb.map_app hM hj.trans hvμ (hM M hMμ β hβ)).2] at hz
      by_cases hβκ : β ∈ κ
      · rw [app_lam hβκ, hj.app_eq_self (Vs_mem_Vs hκl hβκ)] at hz
        have hzκ := SetModel.isTrans_Vs hκO _ (Vs_mem_Vs hκl hβκ) z hz
        exact (hjM z).2 ⟨z, mem_inter.2 ⟨hval z h, by
          rw [hVκ]; exact mem_power.2 (SetModel.isTrans_Vs hκO z hzκ)⟩, (hj.app_eq_self hzκ).symm⟩
      · rw [show app (lam κ Vs) β = ∅ from eq_empty_iff.2 fun w hw => by
          obtain ⟨y, hy, -⟩ := mem_app.1 hw
          obtain ⟨β', hβ', h1⟩ := (mem_lam).1 hy
          exact hβκ ((opair_inj.1 h1).1 ▸ hβ'), hj.emb.map_empty hM hj.trans] at hz
        exact (notMem_empty z hz).elim
  -- so `M` is good
  have hnμ := hj.mem_of_mem hnκ
  obtain ⟨s', hs', h2⟩ := ((by unfold GoodM GoodW IsFunc app ran prod opair; prove_same :
    DP2 (fun c : Fin 5 → setSub (Vs μ) => GoodM (c 0) (c 1) (c 2) (c 3) (c 4)) fun c : Fin 5 → setSub N => GoodM (c 0) (c 1) (c 2) (c 3) (c 4)).map
      hj.emb.emb ![⟨Vs κ, hWμ⟩, ⟨lam κ Vs, hvμ⟩, ⟨D ∩ Vs κ, hDμ⟩, ⟨n, hnμ⟩, ⟨M, hMμ⟩]).1
    ⟨⟨s, hsN⟩, (setEmb hj.trans).isFunc_iff.1 (by
      rw [(setEmb hj.trans).map_omega]; exact hs.isFunc fun k hk => hsub _ (hsZ k hk)), (setEmb hj.trans).goodW_iff.1 hgood⟩
  have h3 := (setEmb hM).isFunc_iff.2 hs'
  rw [(setEmb hM).map_omega] at h3
  exact hbad ⟨s', h3, (setEmb hM).goodW_iff.2 h2⟩

/-- A function on finite sets, given by enumerations of its values. -/
theorem exists_fins_enum {T F : V} (hF : IsFunc F (fins T) (fins T)) : ∃ h, ∀ s, s ∈ fins T →
    (∀ k, k ∈ (omega : V) → app (app h s) k ∈ app F s ∨ app (app h s) k = ∅) ∧ ∀ y, y ∈ app F s → ∃ k, k ∈ (omega : V) ∧ app (app h s) k = y := by
  obtain ⟨h, -, hh⟩ := exists_fn (R := fun s f => (∀ k, k ∈ (omega : V) → app f k ∈ app F s ∨ app f k = ∅) ∧
    ∀ y, y ∈ app F s → ∃ k, k ∈ (omega : V) ∧ app f k = y) (fins T) fun s hs =>
      let ⟨f, _, h1⟩ := exists_enum_omega ∅ (fins_leC_omega (hF.app_mem hs)); ⟨f, h1⟩
  exact ⟨h, hh⟩

section Step

variable {κ D Λ g c X ω₁ σ u t : V}

namespace Tools

variable (h : Tools κ X σ u t) (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X)
include h hΛ hB hX

/-- If the trace of `X` is good, then `X` has a countable end-extension that captures an element of the predense set. -/
theorem exists_capture (hκ : IsLim κ) (hκΛ : κ ∈ Λ) (hω₁ : IsOmega1 ω₁) (hXω : SizeLt X ω₁) {n : V}
    (hG : GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n (X ∩ Vs (succ κ))) :
    ∃ Y, Y ∈ xP ω₁ (Vs Λ) g c ∧ EndExt κ Y X ∧ CapturesD (D ∩ Vs κ) n Y := by
  have hsk := isElem_iff.1 hX
  have hWΛ : Vs κ ⊆ Vs Λ := Vs_mono hκ.1 hΛ.1 (hΛ.1.1 _ hκΛ)
  obtain ⟨s, hs, hp, ⟨i, hi, hiD, y, hy, hyi⟩, he⟩ := hG
  let Z : V := repl omega (app s)
  have hZ : ∀ z, z ∈ Z ↔ ∃ k, k ∈ (omega : V) ∧ z = app s k := fun z => mem_repl
  have hZW : Z ⊆ Vs κ := fun z hz => by obtain ⟨k, hk, rfl⟩ := (hZ z).1 hz; exact hs.app_mem hk
  have hZΛ : Z ⊆ Vs Λ := Subset.trans hZW hWΛ
  have hsZ : ∀ k, k ∈ (omega : V) → app s k ∈ Z := fun k hk => (hZ _).2 ⟨k, hk, rfl⟩
  have hZ0 : ∃ z, z ∈ Z := ⟨_, hsZ ∅ empty_mem_omega⟩
  have hY := isElem_hul_pair hB hX hZΛ hZ0 fun x y hx hy => by
    obtain ⟨k, hk, rfl⟩ := (hZ x).1 hx
    obtain ⟨k', hk', rfl⟩ := (hZ y).1 hy
    obtain ⟨m, hm, h1⟩ := hp k hk k' hk'
    exact h1 ▸ hsZ m hm
  have hXY := subset_hul_left hB hX.1 hZΛ hZ0
  have hZY := subset_hul_right hB hX.1 hZΛ hX.2.1
  -- the elements of the hull in `V_κ`
  have key : ∀ z, z ∈ hul (Vs Λ) g c X Z → z ∈ Vs κ → ∃ f, f ∈ X ∩ Vs (succ κ) ∧ ∃ k, k ∈ (omega : V) ∧ z = app f (app s k) :=
    fun z hz hzV => by
      obtain ⟨f, hf, x, hx, y, hy, rfl⟩ := mem_hul.1 hz
      obtain ⟨k, hk, rfl⟩ := (hZ y).1 hy
      refine ⟨_, mem_inter.2 ⟨hsk.cut hB hf hx h.Vs_mem h.Vs_mem, ?_⟩, k, hk, (app_cut (hs.app_mem hk) hzV).symm⟩
      rw [Vs_succ hκ.1]
      refine mem_power.2 fun p hp => ?_
      obtain ⟨u, v, hu, hv, rfl⟩ := mem_prod.1 (cut_subset _ _ _ _ p hp)
      exact opair_mem_Vs hκ hu hv
  refine ⟨_, mem_xP.2 ⟨hY, sizeLt_hul hω₁.smallCard hXω (SmallCard.repl (by prove_def) hω₁.smallCard.omega_lt)⟩,
    .of_mem hXY fun z hz hzV => ?_, app s i, hZY _ (hsZ i hi), hiD, ?_⟩
  · have hzκ : z ∈ Vs κ := Vs_mono (isOrd_dl hκ.1 X) hκ.1 (dl_subset hκ.1 X) z hzV
    obtain ⟨α, hα, hzα⟩ := mem_sUnion.1 ((mem_Vs (isOrd_dl hκ.1 X)).1 hzV)
    obtain ⟨hαX, hακ⟩ := mem_inter.1 hα
    refine (mem_inter.1 (he α (mem_inter.2 ⟨hαX, ?_⟩) z ?_ (key z hz hzκ))).1
    · rw [Vs_succ hκ.1]; exact mem_power.2 fun β hβ => ord_mem_Vs hκ (hκ.1.trans hβ hακ)
    · rw [app_lam hακ]; exact (mem_Vs (hκ.1.mem hακ)).2 hzα
  · have hbκ := ((isTrans_Vs hκ.1).of_opair_mem (mem_inter.1 hiD).2).2
    rwa [show hul (Vs Λ) g c X Z ∩ sUnion (app s i) = y from ext fun z => by
      rw [mem_inter]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨w, hw, hz⟩ := mem_sUnion.1 h2
        exact (hyi z h2).2 (key z h1 (isTrans_Vs hκ.1 w (isTrans_Vs hκ.1 _ hbκ w hw) z hz))
      · intro hz
        have h2 := mem_sUnion.2 ⟨y, hy, hz⟩
        obtain ⟨f, hf, k, hk, h3⟩ := (hyi z h2).1 hz
        exact ⟨h3 ▸ (isElem_iff.1 hY).app_mem hΛ hB (hXY f (mem_inter.1 hf).1) (hZY _ (hsZ k hk)), h2⟩]

end Tools

end Step

/-- For a strong `κ` with `p ∈ V_κ` the set `capQ` contains a closure point of every function, and the point can contain a given element of `V_κ`. -/
theorem exists_mem_capQ {δ κ D p : V} (hδ : IsInacc δ) (hκδ : κ ∈ δ) (hκ : ∀ l, l ∈ δ → ∃ μ N j, StrongEmb D κ l μ N j)
    (hD : ∀ n, n ∈ (omega : V) → ∃ A, Predense (condQ δ) A ∧ ∀ b, b ∈ A → opair n b ∈ D) (hp : p ∈ condQ δ) (hpκ : p ∈ Vs κ)
    {F z : V} (hF : IsFunc F (fins (Vs κ)) (fins (Vs κ))) (hz : z ∈ Vs κ) : ∃ x, x ∈ capQ κ (D ∩ Vs κ) p ∧ z ∈ x ∧ ClosedUnder F x := by
  have hκO := hδ.1.1.1.mem hκδ
  obtain ⟨_, _, _, h₀⟩ := hκ ∅ (empty_mem_lim hδ.1.1)
  have hκl := h₀.lim
  have hVκ : Vs (succ κ) = power (Vs κ) := Vs_succ hκO
  have hκT : Vs κ ⊆ Vs (succ κ) := fun z hz => by rw [hVκ]; exact mem_power.2 (isTrans_Vs hκO z hz)
  obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
  -- the parameters
  obtain ⟨H, -, hH⟩ := exists_fn (R := fun n h => ∀ x, x ⊆ Vs (succ κ) → x ≼ᶜ omega →
    (∀ s, s ∈ fins x → ∀ k, k ∈ (omega : V) → app (app h s) k ∈ Vs (succ κ) → app (app h s) k ∈ x) →
      GoodM (Vs κ) (lam κ Vs) (D ∩ Vs κ) n x) (omega : V) fun n hn => by
      obtain ⟨A, hA, hAD⟩ := hD n hn
      obtain ⟨E, hE, hE1⟩ := exists_good hδ hκδ hκ hn hA hAD
      obtain ⟨h, hh⟩ := exists_fins_enum hE
      refine ⟨h, fun x hx hxω hcl => hE1 x hx hxω fun s hs y hy => ?_⟩
      have hs' := fins_mono hx s hs
      obtain ⟨k, hk, rfl⟩ := (hh s hs').2 y hy
      exact hcl s hs k hk (fins_subset (hE.app_mem hs') _ hy)
  obtain ⟨hF', hhF⟩ := exists_fins_enum hF
  let σ : V := lam (Vs κ) fun z => succ (rk z)
  let u : V := lam (prod (fins (Vs (succ κ))) (Vs (succ κ))) fun q => pfst q ∪ upair (psnd q) (psnd q)
  let t : V := lam omega succ
  let a : V := opair (opair (opair ∅ (Vs κ)) (opair σ u)) (opair (opair t H) (opair hF' (opair p (opair z κ))))
  obtain ⟨Λ, g, hΛ, haΛ, hB⟩ := exists_isAlg_mem a
  have hpar : ∀ {X : V}, IsElem (Vs Λ) g a X → Tools κ X σ u t ∧ H ∈ X ∧ hF' ∈ X ∧ p ∈ X ∧ z ∈ X ∧ κ ∈ X := fun {X} hX => by
    have hsk := isElem_iff.1 hX
    have h0 : a ∈ X := hsk.const
    have h1 : opair (opair ∅ (Vs κ)) (opair σ u) ∈ X := by simpa [a] using hsk.fst hB h0
    have h2 : opair (opair t H) (opair hF' (opair p (opair z κ))) ∈ X := by simpa [a] using hsk.snd hB h0
    have h3 : opair ∅ (Vs κ) ∈ X := by simpa using hsk.fst hB h1
    have h4 : opair σ u ∈ X := by simpa using hsk.snd hB h1
    have h5 : opair t H ∈ X := by simpa using hsk.fst hB h2
    have h6 : opair hF' (opair p (opair z κ)) ∈ X := by simpa using hsk.snd hB h2
    have h7 : opair p (opair z κ) ∈ X := by simpa using hsk.snd hB h6
    have h8 : opair z κ ∈ X := by simpa using hsk.snd hB h7
    exact ⟨⟨by simpa using hsk.fst hB h3, by simpa using hsk.snd hB h3, by simpa using hsk.fst hB h4, fun z hz => app_lam hz,
      by simpa using hsk.snd hB h4, fun s x hs hx => by rw [app_lam (opair_mem_prod.2 ⟨hs, hx⟩)]; simp, by simpa using hsk.fst hB h5,
      fun k hk => app_lam hk⟩, by simpa using hsk.snd hB h5, by simpa using hsk.fst hB h6, by simpa using hsk.fst hB h7,
      by simpa using hsk.fst hB h8, by simpa using hsk.snd hB h8⟩
  have hκΛ : κ ∈ Λ := by
    have hBB : IsElem (Vs Λ) g a (Vs Λ) := ⟨Subset.refl _, ⟨a, hB.const_mem⟩, hB.opair_mem, fun f hf x hx => Sk.app_mem hB hf hx⟩
    have := (mem_Vs hΛ.1).1 (hpar hBB).2.2.2.2.2
    rwa [rk_ord hκO] at this
  have hpΛ : p ∈ Vs Λ := Vs_mono hκO hΛ.1 (hΛ.1.1 _ hκΛ) p hpκ
  -- the first submodel
  obtain ⟨X₀, hX₀, -, hX₀ω, hX₀p⟩ := (mem_condQ.1 hp).2.1.exists_isElem hB hω₁.smallCard
    (fun x hx => hω₁.sizeLt_iff.2 ((mem_condQ.1 hp).2.2 x hx)) (hB.trans _ (sUnion_mem_Vs hΛ hpΛ)) (S := upair a a)
    (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hB.const_mem)
    ⟨a, by simp⟩ (fins_leC_omega (singleton_mem_fins (X := upair a a) (by simp)))
  -- an end-extension that captures an element of every set
  obtain ⟨Y, hYX, hYc⟩ := (dirClosed_xR (δ := κ) (B := Vs Λ) (g := g) (c := a) hω₁.smallCard).dense_inter hω₁.smallCard
    (isPoset_xR hκO ⟨X₀, mem_xP.2 ⟨hX₀, hX₀ω⟩⟩) hω₁.smallCard.omega_lt (D := fun n X => CapturesD (D ∩ Vs κ) n X) (by prove_def)
    (fun n hn X hX => by
      obtain ⟨hXe, hXω⟩ := mem_xP.1 hX
      obtain ⟨hT, hHX, -⟩ := hpar hXe
      have hsk := isElem_iff.1 hXe
      have h1 : X ∩ Vs (succ κ) ⊆ X := fun z hz => (mem_inter.1 hz).1
      have h2 : X ∩ Vs (succ κ) ⊆ Vs (succ κ) := fun z hz => (mem_inter.1 hz).2
      have hG := hH n hn (X ∩ Vs (succ κ)) h2 (hω₁.sizeLt_iff.1 (SmallCard.subset h1 hXω)) fun s hs k hk hkT => mem_inter.2
        ⟨hsk.app_mem hΛ hB (hsk.app_mem hΛ hB (hsk.app_mem hΛ hB hHX (hT.omega_sub hΛ hB hXe n hn)) (hT.fins_mem hΛ hB hXe h1 h2 hs))
          (hT.omega_sub hΛ hB hXe k hk), hkT⟩
      obtain ⟨Y, hY, h3, h4⟩ := hT.exists_capture hΛ hB hXe hκl hκΛ hω₁ hXω hG
      exact ⟨Y, le_xR.2 ⟨hY, hX, h3⟩, h4⟩)
    (fun n X Y _ hX hYX => by
      obtain ⟨-, hXP, h1⟩ := le_xR.1 hYX
      have hXe := (mem_xP.1 hXP).1
      exact (hpar hXe).1.capturesD_mono hΛ hB hXe hκl h1 hX) (mem_xP.2 ⟨hX₀, hX₀ω⟩)
  obtain ⟨hYP, -, hYX⟩ := le_xR.1 hYX
  obtain ⟨hYe, hYω⟩ := mem_xP.1 hYP
  obtain ⟨hT, -, hFY, -, hzY, -⟩ := hpar hYe
  have hsk := isElem_iff.1 hYe
  have hpU : sUnion p ⊆ Vs κ := fun z hz => by
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hκO y (isTrans_Vs hκO p hpκ y hy) z hz
  have htr : ∀ {b : V}, sUnion b ⊆ Vs κ → Y ∩ Vs κ ∩ sUnion b = Y ∩ sUnion b := fun h => ext fun z => by
    simp only [mem_inter]; exact ⟨fun h1 => ⟨h1.1.1, h1.2⟩, fun h1 => ⟨⟨h1.1, h z h1.2⟩, h1.2⟩⟩
  have h1 : Y ∩ Vs κ ⊆ Y := fun z hz => (mem_inter.1 hz).1
  have h2 : Y ∩ Vs κ ⊆ Vs κ := fun z hz => (mem_inter.1 hz).2
  refine ⟨Y ∩ Vs κ, mem_capQ.2 ⟨h2, hω₁.sizeLt_iff.1 (SmallCard.subset h1 hYω), ?_, fun n hn => ?_⟩, mem_inter.2 ⟨hzY, hz⟩, fun s hs y hy => ?_⟩
  · obtain ⟨hT₀, -, -, hpX, -⟩ := hpar hX₀
    rwa [htr hpU, hYX.inter_sUnion hκO (hT₀.mem_Vs_dl hΛ hB hX₀ hκl hpX hpκ)]
  · obtain ⟨b, hb, hbD, hbY⟩ := hYc n hn
    have hbκ := ((isTrans_Vs hκO).of_opair_mem (mem_inter.1 hbD).2).2
    refine ⟨b, mem_inter.2 ⟨hb, hbκ⟩, hbD, ?_⟩
    rwa [htr fun z hz => ?_]
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hκO y (isTrans_Vs hκO b hbκ y hy) z hz
  · have hs' := fins_mono h2 s hs
    have hy' := fins_subset (hF.app_mem hs') y hy
    obtain ⟨k, hk, rfl⟩ := (hhF s hs').2 y hy
    exact mem_inter.2 ⟨hsk.app_mem hΛ hB (hsk.app_mem hΛ hB hFY (hT.fins_mem hΛ hB hYe h1 (Subset.trans h2 hκT) hs))
      (hT.omega_sub hΛ hB hYe k hk), hy'⟩

/-- **Woodin's capturing theorem for the countable tower.** Below every condition `p` of `ℚ_{<δ}`, where `δ` is a Woodin cardinal (`IsWoodin.hasStrongEmb`), there is a condition `q` whose
elements capture an element of each of countably many predense sets. -/
theorem HasStrongEmb.exists_capturing {δ A p : V} (hδ : HasStrongEmb δ) (hA : ∀ n, n ∈ (omega : V) → Predense (condQ δ) (app A n)) (hp : p ∈ condQ δ) :
    ∃ q κ, q ∈ condQ δ ∧ Pr q p ∧ κ ∈ δ ∧ IsLim κ ∧ omega ∈ κ ∧ sUnion q = Vs κ ∧
      ∀ x, x ∈ q → ∀ n, n ∈ (omega : V) → ∃ b, b ∈ app A n ∧ b ∈ x ∧ x ∩ sUnion b ∈ b := by
  have hδl : IsLim δ := hδ.1.1.1
  have hδO := hδl.1
  let D : V := sep (prod omega (condQ δ)) fun q => psnd q ∈ app A (pfst q)
  have hD : ∀ n b, opair n b ∈ D ↔ (n ∈ (omega : V) ∧ b ∈ condQ δ) ∧ b ∈ app A n := fun n b => by
    rw [mem_sep, opair_mem_prod]; simp
  have hpV := (mem_condQ.1 hp).1
  obtain ⟨κ, hκδ, hpκ, hκ⟩ := hδ.2 D _ ((mem_Vs hδO).1 hpV)
  have hκO := hδO.mem hκδ
  obtain ⟨_, _, _, h₀⟩ := hκ ∅ (empty_mem_lim hδl)
  have hκl := h₀.lim
  have key : ∀ {F z : V}, IsFunc F (fins (Vs κ)) (fins (Vs κ)) → z ∈ Vs κ → ∃ x, x ∈ capQ κ (D ∩ Vs κ) p ∧ z ∈ x ∧ ClosedUnder F x :=
    fun hF hz => exists_mem_capQ hδ.1 hκδ hκ (fun n hn => ⟨_, hA n hn, fun b hb => (hD n b).2 ⟨⟨hn, (hA n hn).1 b hb⟩, hb⟩⟩) hp
      ((mem_Vs hκO).2 hpκ) hF hz
  have hU : sUnion (capQ κ (D ∩ Vs κ) p) = Vs κ := ext fun z => by
    rw [mem_sUnion]
    constructor
    · rintro ⟨x, hx, hz⟩; exact (mem_capQ.1 hx).1 z hz
    · intro hz
      obtain ⟨x, hx, hzx, -⟩ := key (F := lam (fins (Vs κ)) fun s => s) ((isFn_lam _).isFunc fun s hs => by rwa [app_lam hs]) hz
      exact ⟨x, hx, hzx⟩
  refine ⟨capQ κ (D ∩ Vs κ) p, κ, mem_condQ.2 ⟨?_, fun F hF => ?_, fun x hx => (mem_capQ.1 hx).2.1⟩, ⟨?_, fun x hx => (mem_capQ.1 hx).2.2.1⟩,
    hκδ, hκl, h₀.omega_mem, hU, fun x hx n hn => ?_⟩
  · exact isTrans_mem_Vs hδl (fun x hx => mem_power.2 (mem_capQ.1 hx).1) (power_mem_Vs hδl (Vs_mem_Vs hδl hκδ))
  · rw [hU] at hF
    obtain ⟨x, hx, -, h⟩ := key hF (ord_mem_Vs hκl (empty_mem_lim hκl))
    exact ⟨x, hx, h⟩
  · rw [hU]
    intro z hz
    obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
    exact isTrans_Vs hκO y (isTrans_Vs hκO p ((mem_Vs hκO).2 hpκ) y hy) z hz
  · obtain ⟨b, hb, hbD, hbx⟩ := (mem_capQ.1 hx).2.2.2 n hn
    exact ⟨b, ((hD n b).1 (mem_inter.1 hbD).1).2, hb, hbx⟩

end ZFC

end SetModel
