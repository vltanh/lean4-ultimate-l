module

public import UltimateL.Basic.Determinacy.PartitionCardinals
public import UltimateL.Basic.Determinacy.FlipSets
public import UltimateL.Basic.SetTheory.BrouwerKleene
public import UltimateL.Basic.SetTheory.Club
public import UltimateL.Basic.Forcing.SmallForcing

/-!
# The measures of a partition cardinal

Let `l` be a partition cardinal (`IsPC`) and `R` a well-order of a set `S` of size less than `l`. A function `k : S → l` is of type `C` (`OfType R S C k`) if it consists of the
block suprema of a strictly increasing function `S × ω → C` (`IncOn`). The partition measure `pm l R S` consists of the sets of functions from `S` to `l` that contain all functions of
type `C`, for some club `C` in `l`. Everything is proved in ZF.

* `isClub_family`, `isClub_closed`: intersections of fewer than `l` clubs, and closure points of a function. `IsClub.exists_enum`: the increasing enumeration of a club.
* `exists_blocks`: every club has `l` many strictly increasing functions `S × ω → C`, each above the ones before.
* `isUltOn_pm`: `pm l R S` is an ultrafilter on `funcs S l`.
* `pm_restrict`: if `S ⊆ S'`, the restriction of functions from `S'` to `S` carries `pm l R S'` to `pm l R S`.
* `exists_constant`, `pm_complete`: `pm l R S` is closed under intersections of fewer than `l` sets. The proof applies the partition relation to pairs of blocks: a function `F` with
  fewer than `l` values has the same value at both halves of almost all pairs of blocks, because the values at `l` many consecutive blocks are not all different.
* `IsPC.not_leC_power`: `l` does not inject into the power set of an ordinal below `l`.

`pm` is defined by the same formula in all models of ZF.

## References

* A. S. Kechris, E. M. Kleinberg, Y. N. Moschovakis, W. H. Woodin, *The axiom of determinacy, strong partition properties and nonsingular measures*, Cabal Seminar 77–79 (1981).
* P. B. Larson, *Extensions of the axiom of determinacy*, Chapter 5.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Clubs -/

section Clubs

variable {l C α β : V}

theorem isClub_self (hl : SmallCard l) : IsClub l l :=
  ⟨Subset.refl l, fun α hα => ⟨succ α, hl.succ_mem hα, mem_succ.2 (.inr rfl)⟩, fun _ hα _ _ => hα⟩

/-- Below an uncountable regular cardinal the limits of the `ω`-sequences that dominate a function `F` are unbounded. -/
theorem exists_closure_ord (hl : SmallCard l) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ γ, γ ∈ l → F γ ∈ l) (hα : α ∈ l) :
    ∃ β, β ∈ l ∧ α ∈ β ∧ ∀ γ, γ ∈ β → ∃ δ, δ ∈ β ∧ γ ∈ δ ∧ F δ ∈ β := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have hlO := hl.isOrd
  let X : V → V := fun k => natRec (succ α) (fun _ x => succ x ∪ succ (F x)) k
  have hX0 : X ∅ = succ α := natRec_empty (by prove_def)
  have hXs : ∀ {k}, k ∈ (omega : V) → X (succ k) = succ (X k) ∪ succ (F (X k)) := fun hk => natRec_succ (by prove_def) hk
  have hXl : ∀ k, k ∈ (omega : V) → X k ∈ l := fun k hk => omega_induction (P := fun k => X k ∈ l) (by prove_def)
    (by rw [hX0]; exact hl.succ_mem hα) (fun k hk ih => by rw [hXs hk]; exact hlO.union_mem (hl.succ_mem ih) (hl.succ_mem (h _ ih))) hk
  have hm : ∀ {z}, z ∈ bigU omega X ↔ ∃ k, k ∈ (omega : V) ∧ z ∈ X k := mem_bigU
  refine ⟨bigU omega X, ?_, hm.2 ⟨∅, empty_mem_omega, by rw [hX0]; exact mem_succ.2 (.inr rfl)⟩, fun γ hγ => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := hl.bounded hl.omega_lt (F := X) (by prove_def) hXl
    refine (isOrd_sUnion fun x hx => ?_).mem_of_subset_of_mem hlO (fun z hz => ?_) hβ
    · obtain ⟨k, hk, rfl⟩ := (mem_repl).1 hx; exact hlO.mem (hXl k hk)
    · obtain ⟨k, hk, hz⟩ := hm.1 hz; exact (hlO.mem hβ).trans hz (h1 k hk)
  · obtain ⟨k, hk, hγ⟩ := hm.1 hγ
    have h1 : ∀ {z}, z ∈ X (succ k) → z ∈ bigU omega X := fun hz => hm.2 ⟨_, succ_mem_omega hk, hz⟩
    exact ⟨X k, h1 (by rw [hXs hk]; exact mem_union.2 (.inl (mem_succ.2 (.inr rfl)))), hγ, h1 (by rw [hXs hk]; exact mem_union.2 (.inr (mem_succ.2 (.inr rfl))))⟩

/-- The nonzero closure points of a function form a club. -/
theorem isClub_closed (hl : SmallCard l) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : ∀ γ, γ ∈ l → F γ ∈ l) :
    IsClub l (sep l fun α => (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → F β ∈ α) := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have hlO := hl.isOrd
  have hm : ∀ α, α ∈ sep l (fun α => (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → F β ∈ α) ↔ α ∈ l ∧ (∃ β, β ∈ α) ∧ ∀ β, β ∈ α → F β ∈ α := fun α => mem_sep
  refine ⟨fun α hα => ((hm α).1 hα).1, fun α hα => ?_, fun α hα h0 h1 => (hm α).2 ⟨hα, h0, fun β hβ => ?_⟩⟩
  · obtain ⟨β, hβ, hαβ, h1⟩ := exists_closure_ord hl (F := fun δ => bigU δ fun γ => succ (F γ)) (by prove_def)
      (fun δ hδ => hl.sup_mem ⟨δ, hδ, .refl _⟩ hF fun γ hγ => h γ (hlO.trans hγ hδ)) hα
    refine ⟨β, (hm β).2 ⟨hβ, ⟨α, hαβ⟩, fun γ hγ => ?_⟩, hαβ⟩
    obtain ⟨δ, hδ, hγδ, h2⟩ := h1 γ hγ
    have h3 : F γ ∈ bigU δ fun γ => succ (F γ) := (mem_bigU).2 ⟨γ, hγδ, mem_succ.2 (.inr rfl)⟩
    exact (hlO.mem hβ).trans h3 h2
  · obtain ⟨γ, hγ, hγα, hβγ⟩ := h1 β hβ
    exact (hlO.mem hα).trans (((hm γ).1 hγ).2.2 β hβγ) hγα

/-- The intersection of a family of fewer than `l` clubs is a club. -/
theorem isClub_family (hl : SmallCard l) {I : V} (hI : SizeLt I l) {C : V → V} (hC : DT fun c : Fin 1 → V => C (c 0)) (h : ∀ i, i ∈ I → IsClub l (C i)) :
    IsClub l (sep l fun α => ∀ i, i ∈ I → α ∈ C i) := by
  have hC' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => C (f c) := fun hf => hC.subst (t := fun _ => _) fun _ => hf
  have hlO := hl.isOrd
  have hm : ∀ α, α ∈ sep l (fun α => ∀ i, i ∈ I → α ∈ C i) ↔ α ∈ l ∧ ∀ i, i ∈ I → α ∈ C i := fun α => mem_sep
  refine ⟨fun α hα => ((hm α).1 hα).1, fun α hα => ?_, fun α hα h0 h1 => (hm α).2 ⟨hα, fun i hi => (h i hi).2.2 α hα h0 fun β hβ => ?_⟩⟩
  · -- the least element of `C i` above `δ`
    let N : V → V → V := fun i δ => lst fun ξ => ξ ∈ C i ∧ δ ∈ ξ
    have hN : ∀ i δ, i ∈ I → δ ∈ l → N i δ ∈ C i ∧ δ ∈ N i δ := fun i δ hi hδ => by
      obtain ⟨ξ, h1, h2⟩ := (h i hi).2.1 δ hδ
      exact (lst_spec (P := fun ξ => ξ ∈ C i ∧ δ ∈ ξ) (hlO.mem ((h i hi).1 ξ h1)) ⟨h1, h2⟩).2.1
    obtain ⟨β, hβ, hαβ, h1⟩ := exists_closure_ord hl (F := fun δ => bigU I fun i => succ (N i δ)) (by prove_def)
      (fun δ hδ => hl.sup_mem hI (by prove_def) fun i hi => (h i hi).1 _ (hN i δ hi hδ).1) hα
    refine ⟨β, (hm β).2 ⟨hβ, fun i hi => (h i hi).2.2 β hβ ⟨α, hαβ⟩ fun γ hγ => ?_⟩, hαβ⟩
    obtain ⟨δ, hδ, hγδ, h2⟩ := h1 γ hγ
    have hNl := hN i δ hi (hlO.trans hδ hβ)
    have h3 : N i δ ∈ bigU I fun i => succ (N i δ) := (mem_bigU).2 ⟨i, hi, mem_succ.2 (.inr rfl)⟩
    exact ⟨N i δ, hNl.1, (hlO.mem hβ).trans h3 h2, (hlO.mem ((h i hi).1 _ hNl.1)).trans hγδ hNl.2⟩
  · obtain ⟨γ, hγ, h2⟩ := h1 β hβ
    exact ⟨γ, ((hm γ).1 hγ).2 i hi, h2⟩

theorem IsClub.inter (hl : SmallCard l) {D : V} (hC : IsClub l C) (hD : IsClub l D) : IsClub l (C ∩ D) := by
  have h1 : SizeLt (upair C D) l := (SmallCard.subset (fun z hz => by
    rw [mem_union, mem_upair, mem_upair, or_self, or_self]; exact mem_upair.1 hz) (hl.union (hl.singleton C) (hl.singleton D)))
  have h2 := isClub_family hl h1 (C := fun i => i) (.var 0) fun i hi => by rcases mem_upair.1 hi with rfl | rfl <;> assumption
  rwa [show sep l (fun α => ∀ i, i ∈ upair C D → α ∈ i) = C ∩ D from ext fun z => by
    rw [mem_sep, mem_inter]
    exact ⟨fun h => ⟨h.2 C (by simp), h.2 D (by simp)⟩, fun h => ⟨hC.1 z h.1, fun i hi => by rcases mem_upair.1 hi with rfl | rfl; exacts [h.1, h.2]⟩⟩] at h2

/-- **The increasing enumeration of a club.** -/
theorem IsClub.exists_enum (hl : SmallCard l) (hC : IsClub l C) :
    ∃ c, IsFunc c l C ∧ (∀ α β, β ∈ l → α ∈ β → app c α ∈ app c β) ∧ ∀ α, α ∈ l → α ⊆ app c α := by
  have hlO := hl.isOrd
  let E : V → V := recV fun α g => lst fun ξ => ξ ∈ C ∧ ∀ β, β ∈ α → app g β ∈ ξ
  have hE : ∀ α, E α = lst fun ξ => ξ ∈ C ∧ ∀ β, β ∈ α → E β ∈ ξ := fun α => by
    refine (recV_eq (H := fun α g => lst fun ξ => ξ ∈ C ∧ ∀ β, β ∈ α → app g β ∈ ξ) α).trans ?_
    congr 1
    refine funext fun ξ => propext (and_congr_right fun _ => forall_congr' fun β => imp_congr_right fun hβ => ?_)
    rw [app_lam hβ]
  have h1 : ∀ α, α ∈ l → E α ∈ C ∧ ∀ β, β ∈ α → E β ∈ E α := fun α hα => by
    refine IsOrd.induction (P := fun α => α ∈ l → E α ∈ C ∧ ∀ β, β ∈ α → E β ∈ E α) (fun α _ ih hα => ?_) (hlO.mem hα) (by prove_def) hα
    have h2 : ∀ β, β ∈ α → E β ∈ l := fun β hβ => hC.1 _ (ih β hβ (hlO.trans hβ hα)).1
    obtain ⟨δ, hδ, h3⟩ := hl.bounded ⟨α, hα, .refl _⟩ (F := E) (by prove_def) h2
    obtain ⟨ξ, hξ, h4⟩ := hC.2.1 δ hδ
    have hξO := hlO.mem (hC.1 ξ hξ)
    have h5 := (lst_spec (P := fun ξ => ξ ∈ C ∧ ∀ β, β ∈ α → E β ∈ ξ) hξO ⟨hξ, fun β hβ => hξO.trans (h3 β hβ) h4⟩).2.1
    rwa [← hE] at h5
  have h2 : ∀ α, α ∈ l → α ⊆ E α := fun α hα => by
    refine IsOrd.induction (P := fun α => α ∈ l → α ⊆ E α) (fun α _ ih hα β hβ => ?_) (hlO.mem hα) (by prove_def) hα
    have h3 := h1 α hα
    have hβl := hlO.trans hβ hα
    exact (hlO.mem hβl).mem_of_subset_of_mem (hlO.mem (hC.1 _ h3.1)) (ih β hβ hβl) (h3.2 β hβ)
  refine ⟨lam l E, (isFn_lam l).isFunc fun α hα => by rw [app_lam hα]; exact (h1 α hα).1, fun α β hβ hα => ?_, fun α hα => ?_⟩
  · rw [app_lam hβ, app_lam (hlO.trans hα hβ)]; exact (h1 β hβ).2 α hα
  · rw [app_lam hα]; exact h2 α hα

end Clubs

/-! ### Functions of block type along a well-order -/

/-- The function `h : S × ω → C` is strictly increasing for the lexicographic order of `S × ω`, where `S` is ordered by `R`. -/
def IncOn (R S C h : V) : Prop := IsFunc h (prod S omega) C ∧ ∀ w n w' n', w ∈ S → n ∈ (omega : V) → w' ∈ S → n' ∈ (omega : V) →
  opair w w' ∈ R ∨ (w = w' ∧ n ∈ n') → app h (opair w n) ∈ app h (opair w' n')

@[defn] protected theorem DP.incOn {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => IncOn (f c) (g c) (h c) (k c) := by unfold SetModel.IncOn; prove_def

/-- The function `k` on `S` is of type `C`: it consists of the block suprema of a strictly increasing function `S × ω → C`. -/
def OfType (R S C k : V) : Prop := ∃ h, IncOn R S C h ∧ k = bs S h

@[defn] protected theorem DP.ofType {f g h k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) (hk : DT k) :
    DP fun c => OfType (f c) (g c) (h c) (k c) := by unfold SetModel.OfType; prove_def

/-- **The partition measure** on the functions from the set `S`, ordered by `R`, to `l`: the sets that contain all functions of type `C` for some club `C`. -/
noncomputable def pm (l R S : V) : V := sep (power (funcs S l)) fun X => ∃ C, IsClub l C ∧ ∀ k, OfType R S C k → k ∈ X

@[defn] protected theorem DT.pm {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => pm (f c) (g c) (h c) := by
  unfold SetModel.pm; prove_def

section Blocks

variable {l R S S' C D h h' g k w w' m z X ζ : V}

theorem mem_pm : X ∈ pm l R S ↔ X ⊆ funcs S l ∧ ∃ C, IsClub l C ∧ ∀ k, OfType R S C k → k ∈ X := by rw [pm, mem_sep, mem_power]

/-- For the order of an ordinal these are the functions of `Inc`. -/
theorem incOn_memR : IncOn (memR ζ) ζ C h ↔ Inc ζ C h := by
  refine and_congr_right fun _ => forall_congr' fun w => forall_congr' fun m => forall_congr' fun w' => forall_congr' fun m' => ?_
  refine imp_congr_right fun hw => imp_congr_right fun _ => imp_congr_right fun hw' => imp_congr_right fun _ => ?_
  rw [opair_mem_memR]
  simp only [hw, hw', true_and]

theorem mem_app_bs (hw : w ∈ S) : z ∈ app (bs S h) w ↔ ∃ m, m ∈ (omega : V) ∧ z ∈ app h (opair w m) := by rw [bs, app_lam hw, mem_bigU]

theorem IncOn.mono (hh : IncOn R S C h) (hCD : C ⊆ D) : IncOn R S D h := ⟨hh.1.isFn.isFunc fun _ ha => hCD _ (hh.1.app_mem ha), hh.2⟩

theorem OfType.mono (hk : OfType R S C k) (hCD : C ⊆ D) : OfType R S D k := let ⟨h, h1, h2⟩ := hk; ⟨h, h1.mono hCD, h2⟩

/-- The block suprema of a function with values below an uncountable regular cardinal are below it. -/
theorem isFunc_bs (hl : SmallCard l) (hh : IsFunc h (prod S omega) l) : IsFunc (bs S h) S l := by
  refine (isFn_lam S).isFunc fun w hw => ?_
  have h1 : ∀ m, m ∈ (omega : V) → app h (opair w m) ∈ l := fun m hm => hh.app_mem (opair_mem_prod.2 ⟨hw, hm⟩)
  obtain ⟨β, hβ, h2⟩ := hl.bounded hl.omega_lt (F := fun m => app h (opair w m)) (by prove_def) h1
  rw [app_lam hw]
  refine (isOrd_sUnion fun x hx => ?_).mem_of_subset_of_mem hl.isOrd (fun z hz => ?_) hβ
  · obtain ⟨m, hm, rfl⟩ := (mem_repl).1 hx; exact hl.isOrd.mem (h1 m hm)
  · obtain ⟨m, hm, hz⟩ := (mem_bigU).1 hz; exact (hl.isOrd.mem hβ).trans hz (h2 m hm)

theorem OfType.mem_funcs (hl : SmallCard l) (hC : C ⊆ l) (hk : OfType R S C k) : k ∈ funcs S l := by
  obtain ⟨h, h1, rfl⟩ := hk
  exact SetModel.mem_funcs.2 (isFunc_bs hl (h1.mono hC).1)

/-- If the values of `h` at the block `w` are below the first value of `h'` at the block `w'`, the block suprema are in the same order. -/
theorem app_bs_mem (hl : SmallCard l) (hh : IsFunc h (prod S omega) l) (hh' : IncOn R S' l h') (hw : w ∈ S) (hw' : w' ∈ S')
    (h1 : ∀ m, m ∈ (omega : V) → app h (opair w m) ∈ app h' (opair w' ∅)) : app (bs S h) w ∈ app (bs S' h') w' := by
  have h0 := hh'.1.app_mem (opair_mem_prod.2 ⟨hw', empty_mem_omega⟩)
  have h2 := hh'.2 w' ∅ w' (succ ∅) hw' empty_mem_omega hw' (succ_mem_omega empty_mem_omega) (.inr ⟨rfl, mem_succ.2 (.inr rfl)⟩)
  refine (mem_app_bs hw').2 ⟨succ ∅, succ_mem_omega empty_mem_omega, ?_⟩
  refine (hl.isOrd.mem ((isFunc_bs hl hh).app_mem hw)).mem_of_subset_of_mem
    (hl.isOrd.mem (hh'.1.app_mem (opair_mem_prod.2 ⟨hw', succ_mem_omega empty_mem_omega⟩))) (fun z hz => ?_) h2
  obtain ⟨m, hm, hz⟩ := (mem_app_bs hw).1 hz
  exact (hl.isOrd.mem h0).trans hz (h1 m hm)

/-- A function of block type is strictly increasing. -/
theorem OfType.app_mem (hl : SmallCard l) (hC : C ⊆ l) (hk : OfType R S C k) (hw : w ∈ S) (hw' : w' ∈ S) (hR : opair w w' ∈ R) : app k w ∈ app k w' := by
  obtain ⟨h, h1, rfl⟩ := hk
  exact app_bs_mem hl (h1.mono hC).1 (h1.mono hC) hw hw' fun m hm => h1.2 w m w' ∅ hw hm hw' empty_mem_omega (.inl hR)

/-- **Consecutive blocks.** For a club `C` there are `l` many strictly increasing functions `S × ω → C`, each of them above the ones before. -/
theorem exists_blocks (hl : SmallCard l) (hR : IsWellOn R S) (hS : SizeLt S l) (hC : IsClub l C) :
    ∃ H, ∀ i, i ∈ l → IncOn R S C (app H i) ∧ ∀ p, p ∈ prod S omega → i ⊆ app (app H i) p ∧
      ∀ j, j ∈ l → i ∈ j → ∀ q, q ∈ prod S omega → app (app H i) p ∈ app (app H j) q := by
  have hlO := hl.isOrd
  obtain ⟨c, hc, hc1, hc2⟩ := hC.exists_enum hl
  have hW₀ := isWellOn_lexR hR (isWellOn_memR (isOrd_omega (V := V)))
  have hW := isWellOn_lexR (isWellOn_memR hlO) hW₀
  have hWm : ∀ i p j q, i ∈ l → j ∈ l → p ∈ prod S omega → q ∈ prod S omega → (i ∈ j ∨ (i = j ∧ opair p q ∈ lexR R S (memR omega) omega)) →
      opair (opair i p) (opair j q) ∈ lexR (memR l) l (lexR R S (memR omega) omega) (prod S omega) := fun i p j q hi hj hp hq h =>
    opair_mem_lexR.2 ⟨⟨⟨hi, hp⟩, hj, hq⟩, h.imp_left fun h => opair_mem_memR.2 ⟨hi, hj, h⟩⟩
  generalize hWe : lexR (memR l) l (lexR R S (memR omega) omega) (prod S omega) = W at hW hWm
  -- the ranks are below `l`
  let r : V → V → V := fun i p => app (wrk W (prod l (prod S omega))) (opair i p)
  have hrl : ∀ i p, i ∈ l → p ∈ prod S omega → r i p ∈ l := fun i p hi hp => by
    refine hW.wrk_mem hl.1.isCard (opair_mem_prod.2 ⟨hi, hp⟩) (SmallCard.subset (y := prod (succ i) (prod S omega)) (fun z hz => ?_)
      (hl.prod ⟨_, hl.succ_mem hi, .refl _⟩ (hl.prod hS hl.omega_lt)))
    obtain ⟨hz, h1⟩ := (mem_sep).1 hz
    obtain ⟨j, q, hj, hq, rfl⟩ := mem_prod.1 hz
    rw [← hWe] at h1
    refine opair_mem_prod.2 ⟨mem_succ.2 ?_, hq⟩
    exact (opair_mem_lexR.1 h1).2.imp (fun h => (opair_mem_memR.1 h).2.2) fun h => h.1
  have hrm : ∀ i p j q, i ∈ l → j ∈ l → p ∈ prod S omega → q ∈ prod S omega → (i ∈ j ∨ (i = j ∧ opair p q ∈ lexR R S (memR omega) omega)) → r i p ∈ r j q :=
    fun i p j q hi hj hp hq h => (hW.wrk_mem_iff (opair_mem_prod.2 ⟨hi, hp⟩) (opair_mem_prod.2 ⟨hj, hq⟩)).2 (hWm i p j q hi hj hp hq h)
  have hri : ∀ i, i ∈ l → ∀ p, p ∈ prod S omega → i ⊆ r i p := fun i hi => by
    refine IsOrd.induction (P := fun i => i ∈ l → ∀ p, p ∈ prod S omega → i ⊆ r i p) (fun i _ ih hi p hp j hj => ?_) (hlO.mem hi) (by prove_def) hi
    have hjl := hlO.trans hj hi
    exact (hlO.mem hjl).mem_of_subset_of_mem (hlO.mem (hrl i p hi hp)) (ih j hj hjl p hp) (hrm j p i p hjl hi hp hp (.inl hj))
  have ha : ∀ i p, i ∈ l → p ∈ prod S omega → app (app (lam l fun i => lam (prod S omega) fun p => app c (r i p)) i) p = app c (r i p) := fun i p hi hp => by
    rw [app_lam hi, app_lam hp]
  refine ⟨lam l fun i => lam (prod S omega) fun p => app c (r i p), fun i hi => ⟨⟨?_, fun w m w' m' hw hm hw' hm' h => ?_⟩, fun p hp => ⟨?_, fun j hj hij q hq => ?_⟩⟩⟩
  · rw [app_lam hi]
    exact (isFn_lam _).isFunc fun p hp => by rw [app_lam hp]; exact hc.app_mem (hrl i p hi hp)
  · have hp := opair_mem_prod.2 ⟨hw, hm⟩
    have hq := opair_mem_prod.2 ⟨hw', hm'⟩
    rw [ha i _ hi hp, ha i _ hi hq]
    refine hc1 _ _ (hrl i _ hi hq) (hrm i _ i _ hi hi hp hq (.inr ⟨rfl, opair_mem_lexR.2 ⟨⟨⟨hw, hm⟩, hw', hm'⟩, h.imp_right fun h => ⟨h.1, opair_mem_memR.2 ⟨hm, hm', h.2⟩⟩⟩⟩))
  · rw [ha i p hi hp]
    exact Subset.trans (hri i hi p hp) (hc2 _ (hrl i p hi hp))
  · rw [ha i p hi hp, ha j q hj hq]
    exact hc1 _ _ (hrl j q hj hq) (hrm i p j q hi hj hp hq (.inl hij))

/-- There are functions of type `C` above every ordinal below `l`. -/
theorem exists_incOn (hl : SmallCard l) (hR : IsWellOn R S) (hS : SizeLt S l) (hC : IsClub l C) {γ : V} (hγ : γ ∈ l) :
    ∃ h, IncOn R S C h ∧ ∀ p, p ∈ prod S omega → γ ⊆ app h p :=
  let ⟨H, hH⟩ := exists_blocks hl hR hS hC; ⟨app H γ, (hH γ hγ).1, fun p hp => ((hH γ hγ).2 p hp).1⟩

theorem exists_ofType (hl : SmallCard l) (hR : IsWellOn R S) (hS : SizeLt S l) (hC : IsClub l C) : ∃ k, OfType R S C k :=
  let ⟨h, h1, _⟩ := exists_incOn hl hR hS hC (hl.isOrd.trans empty_mem_omega hl.2.1); ⟨_, h, h1, rfl⟩

/-! ### The partition measures are ultrafilters -/

/-- A function of type `C` along a well-order is the transport, along the rank function, of a function of block type on the order type. -/
theorem OfType.exists_inc (hR : IsWellOn R S) (hk : OfType R S C k) :
    ∃ h, Inc (ran (wrk R S)) C h ∧ lam S (fun w => app (bs (ran (wrk R S)) h) (app (wrk R S) w)) = k := by
  obtain ⟨h, hh, rfl⟩ := hk
  obtain ⟨j, -, hj⟩ := exists_fn_of_unique (R := fun ξ w => w ∈ S ∧ app (wrk R S) w = ξ) (ran (wrk R S)) (fun ξ hξ => hR.mem_ran_wrk.1 hξ)
    fun ξ _ w w' h1 h2 => hR.wrk_inj h1.1 h2.1 (h1.2.trans h2.2.symm)
  have hr : ∀ {w}, w ∈ S → app (wrk R S) w ∈ ran (wrk R S) := fun hw => hR.isFunc_wrk.app_mem hw
  have hjr : ∀ {w}, w ∈ S → app j (app (wrk R S) w) = w := fun hw => hR.wrk_inj (hj _ (hr hw)).1 hw (hj _ (hr hw)).2
  have ha : ∀ {ξ m}, ξ ∈ ran (wrk R S) → m ∈ (omega : V) →
      app (lam (prod (ran (wrk R S)) omega) fun p => app h (opair (app j (pfst p)) (psnd p))) (opair ξ m) = app h (opair (app j ξ) m) := fun hξ hm => by
    rw [app_lam (opair_mem_prod.2 ⟨hξ, hm⟩), pfst_opair, psnd_opair]
  refine ⟨lam (prod (ran (wrk R S)) omega) fun p => app h (opair (app j (pfst p)) (psnd p)), ⟨?_, fun ξ m ξ' m' hξ hm hξ' hm' h1 => ?_⟩, ?_⟩
  · refine (isFn_lam _).isFunc fun p hp => ?_
    obtain ⟨ξ, m, hξ, hm, rfl⟩ := mem_prod.1 hp
    rw [ha hξ hm]; exact hh.1.app_mem (opair_mem_prod.2 ⟨(hj ξ hξ).1, hm⟩)
  · rw [ha hξ hm, ha hξ' hm']
    refine hh.2 _ _ _ _ (hj ξ hξ).1 hm (hj ξ' hξ').1 hm' (h1.imp (fun h2 => ?_) fun h2 => ⟨by rw [h2.1], h2.2⟩)
    refine (hR.wrk_mem_iff (hj ξ hξ).1 (hj ξ' hξ').1).1 ?_
    rwa [(hj ξ hξ).2, (hj ξ' hξ').2]
  · refine lam_congr fun w hw => ext fun z => ?_
    rw [mem_app_bs (hr hw), mem_bigU]
    refine exists_congr fun m => and_congr_right fun hm => ?_
    rw [ha (hr hw) hm, hjr hw]

theorem IsPC.smallCard (hl : IsPC l) : SmallCard l := hl.1.smallCard hl.2.1

/-- **The partition measures are ultrafilters.** -/
theorem isUltOn_pm (hl : IsPC l) (hR : IsWellOn R S) (hS : SizeLt S l) : IsUltOn (funcs S l) (pm l R S) where
  sub Z hZ := (mem_pm.1 hZ).1
  up Z Z' hZ h h' := let ⟨C, hC, h1⟩ := (mem_pm.1 hZ).2; mem_pm.2 ⟨h', C, hC, fun k hk => h k (h1 k hk)⟩
  inter Z Z' hZ hZ' := by
    obtain ⟨h1, C, hC, h2⟩ := mem_pm.1 hZ
    obtain ⟨-, D, hD, h3⟩ := mem_pm.1 hZ'
    exact mem_pm.2 ⟨fun z hz => h1 z (mem_inter.1 hz).1, _, hC.inter hl.smallCard hD, fun k hk =>
      mem_inter.2 ⟨h2 k (hk.mono fun z hz => (mem_inter.1 hz).1), h3 k (hk.mono fun z hz => (mem_inter.1 hz).2)⟩⟩
  dich Z hZ := by
    obtain ⟨C, hC, h1⟩ := hl.2.2.2 _ (hR.ran_wrk_mem hl.2.2.1 hS) (sep (funcs (ran (wrk R S)) l) fun k => lam S (fun w => app k (app (wrk R S) w)) ∈ Z)
      fun z hz => ((mem_sep).1 hz).1
    refine h1.imp (fun h1 => mem_pm.2 ⟨hZ, C, hC, fun k hk => ?_⟩) fun h1 => mem_pm.2 ⟨fun z hz => (mem_sdiff.1 hz).1, C, hC, fun k hk => ?_⟩
    · obtain ⟨h, h2, h3⟩ := hk.exists_inc hR
      exact h3 ▸ ((mem_sep).1 (h1 h h2)).2
    · obtain ⟨h, h2, h3⟩ := hk.exists_inc hR
      refine mem_sdiff.2 ⟨hk.mem_funcs hl.smallCard hC.1, fun h4 => h1 h h2 ((mem_sep).2 ⟨?_, h3.symm ▸ h4⟩)⟩
      exact mem_funcs.2 (isFunc_bs hl.smallCard ((incOn_memR.2 h2).mono hC.1).1)
  ne h := by
    obtain ⟨-, C, hC, h1⟩ := mem_pm.1 h
    obtain ⟨k, hk⟩ := exists_ofType hl.smallCard hR hS hC
    exact notMem_empty k (h1 k hk)

/-- **Restriction.** If `S ⊆ S'`, the measure on the functions on `S` is the image of the measure on the functions on `S'` under restriction. -/
theorem pm_restrict (hl : SmallCard l) (hS : S ⊆ S') (hX : X ∈ pm l R S) : sep (funcs S' l) (fun k => rst k S ∈ X) ∈ pm l R S' := by
  obtain ⟨-, C, hC, h1⟩ := mem_pm.1 hX
  refine mem_pm.2 ⟨fun k hk => ((mem_sep).1 hk).1, C, hC, fun k hk => (mem_sep).2 ⟨hk.mem_funcs hl hC.1, h1 _ ?_⟩⟩
  obtain ⟨h, hh, rfl⟩ := hk
  have hs : prod S omega ⊆ prod S' (omega : V) := fun p hp => by
    obtain ⟨w, m, hw, hm, rfl⟩ := mem_prod.1 hp; exact opair_mem_prod.2 ⟨hS w hw, hm⟩
  have ha : ∀ {w m}, w ∈ S → m ∈ (omega : V) → app (rst h (prod S omega)) (opair w m) = app h (opair w m) := fun hw hm =>
    hh.1.app_rst hs (opair_mem_prod.2 ⟨hw, hm⟩)
  refine ⟨rst h (prod S omega), ⟨hh.1.rst hs, fun w m w' m' hw hm hw' hm' h2 => ?_⟩, ?_⟩
  · rw [ha hw hm, ha hw' hm']; exact hh.2 w m w' m' (hS w hw) hm (hS w' hw') hm' h2
  · rw [bs, rst_lam (by prove_def) hS]
    exact lam_congr fun w hw => bigU_congr fun m hm => (ha hw hm).symm

/-! ### Completeness -/

/-- Two strictly increasing functions, the second above the first, form one on two copies of `S`. -/
theorem exists_ofType_pair (hh : IncOn R S C h) (hh' : IncOn R S C h') (h1 : ∀ p q, p ∈ prod S omega → q ∈ prod S omega → app h p ∈ app h' q) :
    ∃ k, OfType (lexR (memR (succ (succ ∅))) (succ (succ ∅)) R S) (prod (succ (succ ∅)) S) C k ∧
      lam S (fun w => app k (opair ∅ w)) = bs S h ∧ lam S (fun w => app k (opair (succ ∅) w)) = bs S h' := by
  classical
  have h01 : succ (∅ : V) ≠ ∅ := succ_ne_empty _
  have h0 : (∅ : V) ∈ succ (succ (∅ : V)) := mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
  have h1' : succ (∅ : V) ∈ succ (succ (∅ : V)) := mem_succ.2 (.inr rfl)
  have h2 : ∀ {i : V}, i ∈ succ (succ (∅ : V)) → i = ∅ ∨ i = succ ∅ := fun hi => (mem_succ.1 hi).imp_left fun hi => (mem_succ.1 hi).resolve_left (notMem_empty _)
  let G : V := lam (prod (prod (succ (succ ∅)) S) omega) fun p =>
    if pfst (pfst p) = ∅ then app h (opair (psnd (pfst p)) (psnd p)) else app h' (opair (psnd (pfst p)) (psnd p))
  have hG0 : ∀ {w m}, w ∈ S → m ∈ (omega : V) → app G (opair (opair ∅ w) m) = app h (opair w m) := fun hw hm => by
    rw [show app G _ = _ from app_lam (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨h0, hw⟩, hm⟩)]
    simp only [pfst_opair, psnd_opair, ite_true]
  have hG1 : ∀ {w m}, w ∈ S → m ∈ (omega : V) → app G (opair (opair (succ ∅) w) m) = app h' (opair w m) := fun hw hm => by
    rw [show app G _ = _ from app_lam (opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨h1', hw⟩, hm⟩)]
    simp only [pfst_opair, psnd_opair, h01, ite_false]
  refine ⟨_, ⟨G, ⟨(isFn_lam _).isFunc fun p hp => ?_, fun v m v' m' hv hm hv' hm' h3 => ?_⟩, rfl⟩, ?_, ?_⟩
  · obtain ⟨v, m, hv, hm, rfl⟩ := mem_prod.1 hp
    obtain ⟨i, w, hi, hw, rfl⟩ := mem_prod.1 hv
    change app G _ ∈ C
    rcases h2 hi with rfl | rfl
    · rw [hG0 hw hm]; exact hh.1.app_mem (opair_mem_prod.2 ⟨hw, hm⟩)
    · rw [hG1 hw hm]; exact hh'.1.app_mem (opair_mem_prod.2 ⟨hw, hm⟩)
  · obtain ⟨i, w, hi, hw, rfl⟩ := mem_prod.1 hv
    obtain ⟨i', w', hi', hw', rfl⟩ := mem_prod.1 hv'
    rw [opair_mem_lexR, opair_mem_memR, opair_inj] at h3
    have h4 : i ∈ i' ∨ (i = i' ∧ (opair w w' ∈ R ∨ (w = w' ∧ m ∈ m'))) := by
      rcases h3 with ⟨-, h3 | h3⟩ | h3
      exacts [.inl h3.2.2, .inr ⟨h3.1, .inl h3.2⟩, .inr ⟨h3.1.1, .inr ⟨h3.1.2, h3.2⟩⟩]
    rcases h2 hi with rfl | rfl <;> rcases h2 hi' with rfl | rfl
    · rw [hG0 hw hm, hG0 hw' hm']; exact hh.2 _ _ _ _ hw hm hw' hm' (h4.resolve_left (mem_irrefl _)).2
    · rw [hG0 hw hm, hG1 hw' hm']; exact h1 _ _ (opair_mem_prod.2 ⟨hw, hm⟩) (opair_mem_prod.2 ⟨hw', hm'⟩)
    · exact (h4.elim (notMem_empty _) fun h => h01 h.1).elim
    · rw [hG1 hw hm, hG1 hw' hm']; exact hh'.2 _ _ _ _ hw hm hw' hm' (h4.resolve_left (mem_irrefl _)).2
  · refine lam_congr fun w hw => ext fun z => ?_
    rw [mem_app_bs (opair_mem_prod.2 ⟨h0, hw⟩), mem_bigU]
    exact exists_congr fun m => and_congr_right fun hm => by rw [hG0 hw hm]
  · refine lam_congr fun w hw => ext fun z => ?_
    rw [mem_app_bs (opair_mem_prod.2 ⟨h1', hw⟩), mem_bigU]
    exact exists_congr fun m => and_congr_right fun hm => by rw [hG1 hw hm]

/-- A function with fewer than `l` values on the functions from `S` to `l` is constant on the functions of type `C`, for some club `C`. -/
theorem exists_constant (hl : IsPC l) (hR : IsWellOn R S) (hS : SizeLt S l) {ρ : V} (hρ : ρ ∈ l) {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0))
    (hFρ : ∀ k, k ∈ funcs S l → F k ∈ ρ) : ∃ C, IsClub l C ∧ ∀ k k', OfType R S C k → OfType R S C k' → F k = F k' := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  have hsl := hl.smallCard
  have hlO := hsl.isOrd
  have h2ω : succ (succ (∅ : V)) ∈ (omega : V) := succ_mem_omega (succ_mem_omega empty_mem_omega)
  have hR₂ := isWellOn_lexR (isWellOn_memR (isOrd_of_mem_omega h2ω)) hR
  have hS₂ : SizeLt (prod (succ (succ ∅)) S) l := hsl.prod ⟨_, hlO.trans h2ω hsl.2.1, .refl _⟩ hS
  -- the pairs of blocks on which `F` has one value
  rcases (isUltOn_pm hl hR₂ hS₂).dich (sep (funcs (prod (succ (succ ∅)) S) l) fun k => F (lam S fun w => app k (opair ∅ w)) = F (lam S fun w => app k (opair (succ ∅) w)))
    (fun k hk => ((mem_sep).1 hk).1) with h | h
  · obtain ⟨-, C, hC, h1⟩ := mem_pm.1 h
    refine ⟨C, hC, fun k k' ⟨h, hh, hk⟩ ⟨h', hh', hk'⟩ => ?_⟩
    have hb : ∀ {g}, IncOn R S C g → ∃ γ, γ ∈ l ∧ ∀ p, p ∈ prod S omega → app g p ∈ γ := fun hg =>
      hsl.bounded (hsl.prod hS hsl.omega_lt) (by prove_def) fun p hp => hC.1 _ (hg.1.app_mem hp)
    obtain ⟨γ, hγ, h2⟩ := hb hh
    obtain ⟨γ', hγ', h3⟩ := hb hh'
    obtain ⟨g, hg, h4⟩ := exists_incOn hsl hR hS hC (hlO.union_mem hγ hγ')
    have key : ∀ {g'}, IncOn R S C g' → (∀ p, p ∈ prod S omega → app g' p ∈ γ ∪ γ') → F (bs S g') = F (bs S g) := fun hg' h5 => by
      obtain ⟨k, hk, h6, h7⟩ := exists_ofType_pair hg' hg fun p q hp hq => h4 q hq _ (h5 p hp)
      rw [← h6, ← h7]; exact ((mem_sep).1 (h1 k hk)).2
    rw [hk, hk', key hh fun p hp => mem_union.2 (.inl (h2 p hp)), key hh' fun p hp => mem_union.2 (.inr (h3 p hp))]
  · obtain ⟨-, C, hC, h1⟩ := mem_pm.1 h
    obtain ⟨H, hH⟩ := exists_blocks hsl hR hS hC
    have h2 : ∀ i j, i ∈ l → j ∈ l → i ∈ j → F (bs S (app H i)) ≠ F (bs S (app H j)) := fun i j hi hj hij h3 => by
      obtain ⟨k, hk, h6, h7⟩ := exists_ofType_pair (hH i hi).1 (hH j hj).1 fun p q hp hq => ((hH i hi).2 p hp).2 j hj hij q hq
      refine (mem_sdiff.1 (h1 k hk)).2 ((mem_sep).2 ⟨hk.mem_funcs hsl hC.1, ?_⟩)
      rwa [h6, h7]
    refine (hl.2.2.1.2 ρ hρ (leC_of (F := fun i => F (bs S (app H i))) (fun i hi => hFρ _ ?_) fun i j hi hj h3 => ?_)).elim
    · exact mem_funcs.2 (isFunc_bs hsl ((hH i hi).1.mono hC.1).1)
    · rcases (hlO.mem hi).trichotomy (hlO.mem hj) with h4 | h4 | h4
      exacts [(h2 i j hi hj h4 h3).elim, h4, (h2 j i hj hi h4 h3.symm).elim]

/-- **Completeness.** The intersection of a family of fewer than `l` sets of the partition measure is in the partition measure. -/
theorem pm_complete (hl : IsPC l) (hR : IsWellOn R S) (hS : SizeLt S l) {I : V} (hI : SizeLt I l) {Y : V → V} (hY : DT fun c : Fin 1 → V => Y (c 0))
    (h : ∀ i, i ∈ I → Y i ∈ pm l R S) : sep (funcs S l) (fun k => ∀ i, i ∈ I → k ∈ Y i) ∈ pm l R S := by
  have hY' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => Y (f c) := fun hf => hY.subst (t := fun _ => _) fun _ => hf
  have hsl := hl.smallCard
  obtain ⟨ρ, hρ, j, hj, hj'⟩ := hI
  have hρO := hsl.isOrd.mem hρ
  -- the least index of a set that does not contain `k`
  let P : V → V → Prop := fun k ξ => ξ = ρ ∨ ∃ i, i ∈ I ∧ app j i = ξ ∧ k ∉ Y i
  have hP : ∀ k, IsOrd (lst (P k)) ∧ P k (lst (P k)) ∧ ∀ γ, γ ∈ lst (P k) → ¬ P k γ := fun k => lst_spec (P := P k) hρO (.inl rfl)
  obtain ⟨C, hC, h1⟩ := exists_constant hl hR hS (hsl.succ_mem hρ) (F := fun k => lst (P k)) (by prove_def) fun k _ =>
    ((hP k).1.mem_succ_iff hρO).2 (lst_subset hρO (P := P k) (.inl rfl))
  refine mem_pm.2 ⟨fun k hk => ((mem_sep).1 hk).1, C, hC, fun k hk => (mem_sep).2 ⟨hk.mem_funcs hsl hC.1, fun i hi => ?_⟩⟩
  by_contra hki
  -- all functions of type `C` are outside one set of the family
  rcases (hP k).2.1 with h2 | ⟨i', hi', h2, -⟩
  · exact (hP k).2.2 (app j i) (h2 ▸ hj.app_mem hi) (.inr ⟨i, hi, rfl, hki⟩)
  · obtain ⟨-, D, hD, h3⟩ := mem_pm.1 (h i' hi')
    obtain ⟨g, hg⟩ := exists_ofType hsl hR hS (hC.inter hsl hD)
    have h4 := h1 k g hk (hg.mono fun z hz => (mem_inter.1 hz).1)
    rcases (hP g).2.1 with h5 | ⟨i'', hi'', h5, h6⟩
    · exact mem_irrefl ρ (by have := hj.app_mem hi'; rwa [h2, h4, h5] at this)
    · obtain rfl := hj' i'' i' hi'' hi' (h5.trans (h4.symm.trans h2.symm))
      exact h6 (h3 g (hg.mono fun z hz => (mem_inter.1 hz).2))

/-- **No long sequences of subsets.** A partition cardinal does not inject into the power set of a smaller ordinal. -/
theorem IsPC.not_leC_power (hl : IsPC l) {γ : V} (hγ : γ ∈ l) : ¬ l ≼ᶜ power γ := by
  rintro ⟨e, he, he'⟩
  have hsl := hl.smallCard
  have hlO := hsl.isOrd
  have h1ω : succ (∅ : V) ∈ (omega : V) := succ_mem_omega empty_mem_omega
  have h0 : (∅ : V) ∈ succ (∅ : V) := mem_succ.2 (.inr rfl)
  have hR := isWellOn_memR (isOrd_of_mem_omega h1ω)
  have hS : SizeLt (succ (∅ : V)) l := ⟨_, hlO.trans h1ω hsl.2.1, .refl _⟩
  have hU := isUltOn_pm hl hR hS
  let B : V → V := fun ξ => sep (funcs (succ ∅) l) fun k => ξ ∈ app e (app k ∅)
  have hB : ∀ ξ k, k ∈ B ξ ↔ k ∈ funcs (succ ∅) l ∧ ξ ∈ app e (app k ∅) := fun ξ k => mem_sep
  have h1 := pm_complete hl hR hS ⟨γ, hγ, .refl _⟩ (Y := fun ξ => sep (funcs (succ ∅) l) fun k => ξ ∈ app e (app k ∅) ↔ B ξ ∈ pm l (memR (succ ∅)) (succ ∅)) (by prove_def)
    fun ξ _ => by
      rcases hU.dich (B ξ) fun k hk => ((hB ξ k).1 hk).1 with h2 | h2
      · exact hU.up _ _ h2 (fun k hk => (mem_sep).2 ⟨((hB ξ k).1 hk).1, iff_of_true ((hB ξ k).1 hk).2 h2⟩) fun k hk => ((mem_sep).1 hk).1
      · refine hU.up _ _ h2 (fun k hk => (mem_sep).2 ⟨(mem_sdiff.1 hk).1, iff_of_false (fun h3 => (mem_sdiff.1 hk).2 ((hB ξ k).2 ⟨(mem_sdiff.1 hk).1, h3⟩)) ?_⟩)
          fun k hk => ((mem_sep).1 hk).1
        exact (hU.sdiff_mem_iff fun k hk => ((hB ξ k).1 hk).1).1 h2
  obtain ⟨-, C, hC, h2⟩ := mem_pm.1 h1
  obtain ⟨H, hH⟩ := exists_blocks hsl hR hS hC
  have h0l := hlO.trans empty_mem_omega hsl.2.1
  have h1l := hlO.trans h1ω hsl.2.1
  have h3 : ∀ {i}, i ∈ l → bs (succ ∅) (app H i) ∈ funcs (succ ∅) l ∧ ∀ ξ, ξ ∈ γ → (ξ ∈ app e (app (bs (succ ∅) (app H i)) ∅) ↔ B ξ ∈ pm l (memR (succ ∅)) (succ ∅)) := fun {i} hi => by
    obtain ⟨h4, h5⟩ := (mem_sep).1 (h2 _ ⟨_, (hH i hi).1, rfl⟩)
    exact ⟨h4, fun ξ hξ => ((mem_sep).1 (h5 ξ hξ)).2⟩
  have hv : ∀ {i}, i ∈ l → app (bs (succ ∅) (app H i)) ∅ ∈ l := fun hi => (mem_funcs.1 (h3 hi).1).app_mem h0
  have h4 : app (bs (succ ∅) (app H ∅)) ∅ ∈ app (bs (succ ∅) (app H (succ ∅))) ∅ :=
    app_bs_mem hsl ((hH ∅ h0l).1.mono hC.1).1 ((hH _ h1l).1.mono hC.1) h0 h0 fun m hm =>
      ((hH ∅ h0l).2 _ (opair_mem_prod.2 ⟨h0, hm⟩)).2 _ h1l h0 _ (opair_mem_prod.2 ⟨h0, empty_mem_omega⟩)
  have h5 := he' _ _ (hv h0l) (hv h1l) (ext fun ξ => ⟨fun h => ?_, fun h => ?_⟩)
  · exact mem_irrefl _ (h5 ▸ h4)
  · have := mem_power.1 (he.app_mem (hv h0l)) ξ h; exact ((h3 h1l).2 ξ this).2 (((h3 h0l).2 ξ this).1 h)
  · have := mem_power.1 (he.app_mem (hv h1l)) ξ h; exact ((h3 h0l).2 ξ this).2 (((h3 h1l).2 ξ this).1 h)

end Blocks

/-! ### Uniform definitions -/

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.incOn (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => IncOn (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.IncOn; prove_up

@[defnu] protected theorem UP.ofType (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => OfType (f A c) (g A c) (h A c) (k A c) := by
  unfold SetModel.OfType; prove_up

@[defnu] protected theorem UT.pm (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => pm (f A c) (g A c) (h A c) := by unfold SetModel.pm; prove_up

end Uniform

end SetModel
