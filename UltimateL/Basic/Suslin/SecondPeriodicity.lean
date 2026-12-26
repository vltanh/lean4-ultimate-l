module

public import UltimateL.Basic.Determinacy.Lipschitz
public import UltimateL.Basic.Determinacy.Theta
public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# Second periodicity for semiscales

Let `Q` be a set of reals and `allR Q` the set of the reals `x` with `jn x a ∈ Q` for all reals `a`. Under AD and dependent choice for the reals, a semiscale `φ` on `Q` whose later functions refine
the earlier ones gives a semiscale `pnm φ Q` on `allR Q`.

* `ctn m β`: the finite sequence with the code `m`, followed by the real `β`. `cns v β`: the number `v`, followed by `β`.
* `PLe φ m x w`: the second player has a winning strategy in the game in which the players choose reals `α` and `β`, and the second player wins if
  `φ_m(x, ctn m α) ≤ φ_m(w, ctn m β)`. The strategy is given by the code of a Lipschitz function.
* `AD.not_pLe_descending`: there is no sequence in `allR Q` in which no member is below the next one for `PLe φ m`. So `PLe φ m` is a prewellorder of `allR Q`, and `app (pnm φ Q) m` is its norm
  (`AD.exists_isNm_pnm`, `AD.pnm_subset_iff`).
* `AD.isSemiscale_pnm`: these norms form a semiscale.
* `AD.isSuslin_all`: the Suslin sets are closed under universal quantification over the reals. `AD.scs_ex`, `AD.scs_all`, `AD.isRealClass_SCS`: the Suslin and co-Suslin sets are closed under
  both quantifiers over the reals and under real formulas.

## Reference

* Y. N. Moschovakis, *Descriptive set theory*, Section 6C.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-! ### Finite sequences followed by a real -/

section Concat

variable {a f v β β' m k : V}

open Classical in
/-- The digit `k` of the sequence that consists of the number `v` and the digits of `β`. -/
noncomputable def cnd (v β k : V) : V := if k = ∅ then v else app β (sUnion k)

open Classical in
@[defn] protected theorem DT.cnd {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => cnd (f c) (g c) (h c) := by
  unfold SetModel.cnd
  exact .ite (by prove_def) hf (by prove_def)

/-- The number `v`, followed by the digits of `β`. -/
noncomputable def cns (v β : V) : V := lam omega (cnd v β)

@[defn] protected theorem DT.cns {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cns (f c) (g c) := by unfold SetModel.cns; prove_def

theorem app_cns_empty (v β : V) : app (cns v β) ∅ = v := by rw [cns, app_lam empty_mem_omega, cnd, ite_eq_left rfl]

theorem app_cns_succ (v β : V) (hk : k ∈ (omega : V)) : app (cns v β) (succ k) = app β k := by
  rw [cns, app_lam (succ_mem_omega hk), cnd, ite_eq_right (succ_ne_empty k), sUnion_succ (isOrd_of_mem_omega hk).1]

theorem cns_mem (hv : v ∈ (omega : V)) (hβ : β ∈ Rl V) : cns v β ∈ Rl V := mem_Rl.2 ((isFn_lam _).isFunc fun k hk => by
  rcases omega_cases hk with rfl | ⟨j, hj, rfl⟩
  · exact (app_cns_empty v β).symm ▸ hv
  · exact (app_cns_succ v β hj).symm ▸ (mem_Rl.1 hβ).app_mem hj)

/-- The first `k` digits of `β` determine the first `k + 1` digits of `cns v β`. -/
theorem rst_cns (hv : v ∈ (omega : V)) (hβ : β ∈ Rl V) (hβ' : β' ∈ Rl V) (hk : k ∈ (omega : V)) (h : rst β k = rst β' k) : rst (cns v β) (succ k) = rst (cns v β') (succ k) := by
  have h1 := mem_omega_subset (succ_mem_omega hk)
  have h2 := mem_omega_subset hk
  refine ((mem_Rl.1 (cns_mem hv hβ)).rst h1).ext ((mem_Rl.1 (cns_mem hv hβ')).rst h1) fun i hi => ?_
  rw [(mem_Rl.1 (cns_mem hv hβ)).app_rst h1 hi, (mem_Rl.1 (cns_mem hv hβ')).app_rst h1 hi]
  rcases omega_cases (h1 i hi) with rfl | ⟨j, hj, rfl⟩
  · rw [app_cns_empty, app_cns_empty]
  · have hjk : j ∈ k := by
      rcases mem_succ.1 hi with h3 | rfl
      · exact (isOrd_of_mem_omega hk).trans (mem_succ.2 (.inr rfl)) h3
      · exact mem_succ.2 (.inr rfl)
    rw [app_cns_succ v β hj, app_cns_succ v β' hj, ← (mem_Rl.1 hβ).app_rst h2 hjk, h, (mem_Rl.1 hβ').app_rst h2 hjk]

/-- A Lipschitz function after `cns v` is a contraction. -/
theorem IsLip.isContr_cns (hf : IsLip f) (hv : v ∈ (omega : V)) : IsContr (lam (Rl V) fun β => app f (cns v β)) := by
  refine ⟨(isFn_lam _).isFunc fun β hβ => by rw [app_lam hβ]; exact hf.1.app_mem (cns_mem hv hβ), fun β β' k hβ hβ' hk h => ?_⟩
  rw [app_lam hβ, app_lam hβ']
  exact hf.2 _ _ _ (cns_mem hv hβ) (cns_mem hv hβ') (succ_mem_omega hk) (rst_cns hv hβ hβ' hk h)

/-- The digits of the finite sequence with the code `m`, followed by the digits of `β`. -/
noncomputable def ctn (m β : V) : V := sUnion (sep (Rl V) fun z => ∃ k, k ∈ (omega : V) ∧ encn z k = m ∧ ∀ i, i ∈ (omega : V) → app z (adn k i) = app β i)

@[defn] protected theorem DT.ctn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => ctn (f c) (g c) := by unfold SetModel.ctn; prove_def

theorem adn_cases (hk : k ∈ (omega : V)) {j : V} (hj : j ∈ (omega : V)) : j ∈ k ∨ ∃ i, i ∈ (omega : V) ∧ j = adn k i := by
  refine omega_induction (P := fun j => j ∈ k ∨ ∃ i, i ∈ (omega : V) ∧ j = adn k i) (by prove_def) ?_ (fun j hj ih => ?_) hj
  · rcases omega_cases hk with rfl | ⟨i, hi, rfl⟩
    · exact .inr ⟨∅, empty_mem_omega, (adn_empty _).symm⟩
    · exact .inl (empty_mem_succ hi)
  · rcases ih with h | ⟨i, hi, rfl⟩
    · rcases ((isOrd_of_mem_omega (succ_mem_omega hj)).subset_iff (isOrd_of_mem_omega hk)).1 (fun z hz => by
        rcases mem_succ.1 hz with h1 | rfl
        · exact (isOrd_of_mem_omega hk).trans h1 h
        · exact h) with h1 | h1
      · exact .inl h1
      · exact .inr ⟨∅, empty_mem_omega, by rw [adn_empty, h1]⟩
    · exact .inr ⟨succ i, succ_mem_omega hi, (adn_succ _ hi).symm⟩

theorem ctn_unique {z z' k' : V} (hz : z ∈ Rl V) (hz' : z' ∈ Rl V) (hk : k ∈ (omega : V)) (hk' : k' ∈ (omega : V)) (h : encn z k = encn z' k')
    (h1 : ∀ i, i ∈ (omega : V) → app z (adn k i) = app β i) (h2 : ∀ i, i ∈ (omega : V) → app z' (adn k' i) = app β i) : z = z' := by
  obtain ⟨rfl, h3⟩ := encn_inj hz hz' hk hk' h
  refine Rl_ext hz hz' fun j hj => ?_
  have h4 := mem_omega_subset hk
  rcases adn_cases hk hj with h5 | ⟨i, hi, rfl⟩
  · rw [← (mem_Rl.1 hz).app_rst h4 h5, h3, (mem_Rl.1 hz').app_rst h4 h5]
  · rw [h1 i hi, h2 i hi]

theorem ctn_eq {z : V} (hz : z ∈ Rl V) (hk : k ∈ (omega : V)) (h1 : ∀ i, i ∈ (omega : V) → app z (adn k i) = app β i) : ctn (encn z k) β = z := by
  have hm : ∀ y, y ∈ sep (Rl V) (fun y => ∃ k', k' ∈ (omega : V) ∧ encn y k' = encn z k ∧ ∀ i, i ∈ (omega : V) → app y (adn k' i) = app β i) ↔
      y ∈ Rl V ∧ ∃ k', k' ∈ (omega : V) ∧ encn y k' = encn z k ∧ ∀ i, i ∈ (omega : V) → app y (adn k' i) = app β i := fun y => mem_sep
  refine SetModel.ext fun w => mem_sUnion.trans ⟨fun ⟨y, hy, hw⟩ => ?_, fun hw => ⟨z, (hm z).2 ⟨hz, k, hk, rfl, h1⟩, hw⟩⟩
  obtain ⟨hy, k', hk', h2, h3⟩ := (hm y).1 hy
  rwa [ctn_unique hy hz hk' hk h2 h3 h1] at hw

/-- `ctn (encn a k) β` consists of the first `k` digits of `a` and the digits of `β`. -/
theorem ctn_spec (ha : a ∈ Rl V) (hk : k ∈ (omega : V)) (hβ : β ∈ Rl V) :
    ctn (encn a k) β ∈ Rl V ∧ rst (ctn (encn a k) β) k = rst a k ∧ ∀ i, i ∈ (omega : V) → app (ctn (encn a k) β) (adn k i) = app β i := by
  obtain ⟨z, hz, h1, h2⟩ : ∃ z, z ∈ Rl V ∧ rst z k = rst a k ∧ ∀ i, i ∈ (omega : V) → app z (adn k i) = app β i := by
    refine omega_induction (P := fun k => ∀ β, β ∈ Rl V → ∃ z, z ∈ Rl V ∧ rst z k = rst a k ∧ ∀ i, i ∈ (omega : V) → app z (adn k i) = app β i) (by prove_def)
      (fun β hβ => ⟨β, hβ, by rw [rst_empty, rst_empty], fun i hi => by rw [empty_adn hi]⟩) (fun k hk ih β hβ => ?_) hk β hβ
    have hv := (mem_Rl.1 ha).app_mem hk
    obtain ⟨z, hz, h1, h2⟩ := ih _ (cns_mem hv hβ)
    refine ⟨z, hz, ?_, fun i hi => ?_⟩
    · have h3 := h2 ∅ empty_mem_omega
      rw [adn_empty, app_cns_empty] at h3
      rw [← (mem_Rl.1 hz).snoc_rst hk, ← (mem_Rl.1 ha).snoc_rst hk, h1, h3]
    · rw [succ_adn _ hi, ← adn_succ _ hi, h2 _ (succ_mem_omega hi), app_cns_succ _ _ hi]
  rw [← encn_congr hz ha hk h1, ctn_eq hz hk h2]
  exact ⟨hz, h1, h2⟩

/-- The digit `k` of `a` can be moved from the finite sequence to the real. -/
theorem ctn_succ (ha : a ∈ Rl V) (hk : k ∈ (omega : V)) (hβ : β ∈ Rl V) : ctn (encn a (succ k)) β = ctn (encn a k) (cns (app a k) β) := by
  have hv := (mem_Rl.1 ha).app_mem hk
  obtain ⟨h1, h2, h3⟩ := ctn_spec ha hk (cns_mem hv hβ)
  have h4 := h3 ∅ empty_mem_omega
  rw [adn_empty, app_cns_empty] at h4
  have h5 : rst (ctn (encn a k) (cns (app a k) β)) (succ k) = rst a (succ k) := by rw [← (mem_Rl.1 h1).snoc_rst hk, ← (mem_Rl.1 ha).snoc_rst hk, h2, h4]
  rw [← encn_congr h1 ha (succ_mem_omega hk) h5]
  exact ctn_eq h1 (succ_mem_omega hk) fun i hi => by rw [succ_adn _ hi, ← adn_succ _ hi, h3 _ (succ_mem_omega hi), app_cns_succ _ _ hi]

/-- Every natural number is the code of a finite sequence. -/
theorem exists_encn (hm : m ∈ (omega : V)) : ∃ z k, z ∈ Rl V ∧ k ∈ (omega : V) ∧ encn z k = m := by
  refine (isOrd_of_mem_omega hm).induction (P := fun m => m ∈ (omega : V) → ∃ z k, z ∈ Rl V ∧ k ∈ (omega : V) ∧ encn z k = m) (fun m _ ih hm => ?_) (by prove_def) hm
  by_cases h0 : m = ∅
  · exact ⟨_, ∅, cstR_mem empty_mem_omega, empty_mem_omega, by rw [encn_empty, h0]⟩
  · obtain ⟨i, v, hi, hv, rfl⟩ := exists_pr hm h0
    obtain ⟨z, k, hz, hk, h1⟩ := ih i (mem_pr hi hv).1 hi
    obtain ⟨h2, h3, h4⟩ := ctn_spec hz hk (cstR_mem hv)
    have h5 := h4 ∅ empty_mem_omega
    rw [adn_empty, app_cstR empty_mem_omega] at h5
    exact ⟨_, succ k, h2, succ_mem_omega hk, by rw [encn_succ _ hk, h5, encn_congr h2 hz hk h3, h1]⟩

theorem ctn_mem (hm : m ∈ (omega : V)) (hβ : β ∈ Rl V) : ctn m β ∈ Rl V := by
  obtain ⟨z, k, hz, hk, rfl⟩ := exists_encn hm
  exact (ctn_spec hz hk hβ).1

theorem subset_encn (ha : a ∈ Rl V) (hk : k ∈ (omega : V)) : k ⊆ encn a k := by
  refine omega_induction (P := fun k => k ⊆ encn a k) (by prove_def) (fun z hz => (notMem_empty z hz).elim) (fun k hk ih z hz => ?_) hk
  have h1 := encn_mem ha hk
  have h2 := (mem_Rl.1 ha).app_mem hk
  rw [encn_succ _ hk]
  have h3 := (mem_pr h1 h2).1
  have h4 := isOrd_of_mem_omega (pr_mem h1 h2)
  rcases mem_succ.1 hz with h | rfl
  · exact h4.trans (ih z h) h3
  · exact (isOrd_of_mem_omega hk).mem_of_subset_of_mem h4 ih h3

end Concat

/-! ### The games -/

/-- The set of the reals `x` with `jn x a ∈ Q` for all reals `a`. -/
noncomputable def allR (Q : V) : V := sep (Rl V) fun x => ∀ a, a ∈ Rl V → jn x a ∈ Q

@[defn] protected theorem DT.allR {f : (Fin n → V) → V} (hf : DT f) : DT fun c => allR (f c) := by unfold SetModel.allR; prove_def

theorem mem_allR {Q x : V} : x ∈ allR Q ↔ x ∈ Rl V ∧ ∀ a, a ∈ Rl V → jn x a ∈ Q := mem_sep

/-- The second player has a winning strategy, with the code `d`, in the game with the values of `φ_m` at the points `(x, ctn m α)` and `(w, ctn m β)`: the first player chooses `α`, the second
player `β`, and the second player wins if the value for `β` is not smaller. -/
def PLe (φ m x w : V) : Prop := ∃ d, d ∈ Rl V ∧ ∀ α, α ∈ Rl V → app (app φ m) (jn x (ctn m α)) ⊆ app (app φ m) (jn w (ctn m (lip (sgc V) d α)))

@[defn] protected theorem DP.pLe {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) : DP fun c => PLe (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by
  unfold SetModel.PLe; prove_def

/-- The norms of the relations `PLe φ m` on the set `allR Q`. -/
noncomputable def pnm (φ Q : V) : V := lam omega fun m => lam (allR Q) fun x => lst fun ξ => ∃ g α, IsNm (allR Q) g α ∧
  (∀ y z, y ∈ allR Q → z ∈ allR Q → (PLe φ m y z ↔ app g y ⊆ app g z)) ∧ ξ = app g x

@[defn] protected theorem DT.pnm {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => pnm (f c) (g c) := by unfold SetModel.pnm; prove_def

section Uniform

variable {f g h k : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.ctn (hf : UT f) (hg : UT g) : UT fun A c => ctn (f A c) (g A c) := by unfold SetModel.ctn SetModel.adn; prove_up

@[defnu] protected theorem UT.allR (hf : UT f) : UT fun A c => allR (f A c) := by unfold SetModel.allR; prove_up

@[defnu] protected theorem UP.pLe (hf : UT f) (hg : UT g) (hh : UT h) (hk : UT k) : UP fun A c => PLe (f A c) (g A c) (h A c) (k A c) := by unfold SetModel.PLe; prove_up

@[defnu] protected theorem UT.pnm (hf : UT f) (hg : UT g) : UT fun A c => pnm (f A c) (g A c) := by unfold SetModel.pnm; prove_up

end Uniform

section Games

variable {φ Q m x w y : V}

theorem pLe_iff_exists_isLip :
    PLe φ m x w ↔ ∃ f, IsLip f ∧ ∀ α, α ∈ Rl V → app (app φ m) (jn x (ctn m α)) ⊆ app (app φ m) (jn w (ctn m (app f α))) := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨_, isSegC_sgc.isLip hd, fun α hα => by rw [app_lam hα]; exact h α hα⟩
  · rintro ⟨f, hf, h⟩
    obtain ⟨d, hd, h1⟩ := isSegC_sgc.exists_lip hf
    exact ⟨d, hd, fun α hα => by rw [h1 α hα]; exact h α hα⟩

theorem PLe.trans (h : PLe φ m x y) (h' : PLe φ m y w) : PLe φ m x w := by
  obtain ⟨f, hf, h1⟩ := pLe_iff_exists_isLip.1 h
  obtain ⟨g, hg, h2⟩ := pLe_iff_exists_isLip.1 h'
  exact pLe_iff_exists_isLip.2 ⟨_, hg.comp hf, fun α hα => by rw [app_lam hα]; exact Subset.trans (h1 α hα) (h2 _ (hf.1.app_mem hα))⟩

/-- **The games are determined** under AD: if the second player has no winning strategy, the first player has a contraction that wins. -/
theorem AD.exists_isContr_of_not_pLe (h : AD V) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) (hx : x ∈ allR Q) (hw : w ∈ allR Q) (hn : ¬ PLe φ m x w) :
    ∃ f, IsContr f ∧ ∀ β, β ∈ Rl V → app (app φ m) (jn w (ctn m β)) ∈ app (app φ m) (jn x (ctn m (app f β))) := by
  have ho : ∀ {x α}, x ∈ allR Q → α ∈ Rl V → IsOrd (app (app φ m) (jn x (ctn m α))) := fun hx hα => hφ.isOrd m _ hm ((mem_allR.1 hx).2 _ (ctn_mem hm hα))
  have hA : ∀ {α β}, α ∈ Rl V → β ∈ Rl V → (jn α β ∈ sep (Rl V) (fun z => ¬ app (app φ m) (jn x (ctn m (evn z))) ⊆ app (app φ m) (jn w (ctn m (odd z)))) ↔
      ¬ app (app φ m) (jn x (ctn m α)) ⊆ app (app φ m) (jn w (ctn m β))) := fun hα hβ => by
    rw [mem_sep, and_iff_right (jn_mem hα hβ), evn_jn hα hβ, odd_jn hα hβ]
  rcases (h (sep (Rl V) fun z => ¬ app (app φ m) (jn x (ctn m (evn z))) ⊆ app (app φ m) (jn w (ctn m (odd z)))) fun z hz => ((mem_sep).1 hz).1).lip with ⟨f, hf, h1⟩ | ⟨f, hf, h1⟩
  · refine ⟨f, hf, fun β hβ => ?_⟩
    have h2 := hf.1.app_mem hβ
    exact not_not.1 fun h3 => (hA h2 hβ).1 (h1 β hβ) (((ho hw hβ).not_mem_iff (ho hx h2)).1 h3)
  · exact (hn (pLe_iff_exists_isLip.2 ⟨f, hf, fun α hα => not_not.1 fun h2 => h1 α hα ((hA hα (hf.1.app_mem hα)).2 h2)⟩)).elim

/-- **There is no sequence in `allR Q` in which no member is below the next one.** The winning contractions of the first player have a common fixed point, along which the values descend. -/
theorem AD.not_pLe_descending (h : AD V) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) {s : V} (hs : IsFunc s omega (allR Q))
    (h1 : ∀ i, i ∈ (omega : V) → ¬ PLe φ m (app s i) (app s (succ i))) : False := by
  obtain ⟨c, hc, h2⟩ := h.exists_seq (P := fun i c => IsContr (lam (Rl V) (lip (sgc V) c)) ∧
    ∀ β, β ∈ Rl V → app (app φ m) (jn (app s (succ i)) (ctn m β)) ∈ app (app φ m) (jn (app s i) (ctn m (lip (sgc V) c β)))) fun i hi => by
      obtain ⟨f, hf, h2⟩ := h.exists_isContr_of_not_pLe hφ hm (hs.app_mem hi) (hs.app_mem (succ_mem_omega hi)) (h1 i hi)
      obtain ⟨c, hc, h3⟩ := isSegC_sgc.exists_lip hf.isLip
      refine ⟨c, hc, ?_, fun β hβ => by rw [h3 β hβ]; exact h2 β hβ⟩
      rwa [show lam (Rl V) (lip (sgc V) c) = f from (isFn_lam _).ext hf.1.isFn fun β hβ => by rw [app_lam hβ, h3 β hβ]]
  have hF : ∀ i, i ∈ (omega : V) → app (lam omega fun i => lam (Rl V) (lip (sgc V) (app c i))) i = lam (Rl V) (lip (sgc V) (app c i)) := fun i hi => app_lam hi
  obtain ⟨X, hX, h3⟩ := exists_fixed (F := lam omega fun i => lam (Rl V) (lip (sgc V) (app c i))) fun i hi => by rw [hF i hi]; exact (h2 i hi).1
  refine not_descending_from (F := fun i => app (app φ m) (jn (app s i) (ctn m (app X i)))) (by prove_def) empty_mem_omega fun i hi _ => ?_
  have h4 := hX.app_mem (succ_mem_omega hi)
  have h5 := (h2 i hi).2 _ h4
  rwa [← app_lam (F := lip (sgc V) (app c i)) h4, ← hF i hi, ← h3 i hi] at h5

/-- Every nonempty subset of `allR Q` has a least element for `PLe φ m`. -/
theorem AD.exists_least_pLe (h : AD V) (hd : DCon (Rl V)) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) {B : V} (hB : B ⊆ allR Q) (h0 : ∃ x, x ∈ B) :
    ∃ x, x ∈ B ∧ ∀ y, y ∈ B → PLe φ m x y := by
  by_contra hcon
  obtain ⟨x₀, hx₀⟩ := h0
  obtain ⟨s, hs, -, h1⟩ := (hd.sub fun x hx => (mem_allR.1 (hB x hx)).1).exists_seq (R := fun x y => ¬ PLe φ m x y) hx₀ fun x hx => by
    by_contra h2
    exact hcon ⟨x, hx, fun y hy => by_contra fun h3 => h2 ⟨y, hy, h3⟩⟩
  exact h.not_pLe_descending hφ hm (hs.isFn.isFunc fun i hi => hB _ (hs.app_mem hi)) h1

theorem AD.pLe_total (h : AD V) (hd : DCon (Rl V)) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) (hx : x ∈ allR Q) (hw : w ∈ allR Q) : PLe φ m x w ∨ PLe φ m w x := by
  obtain ⟨z, hz, h1⟩ := h.exists_least_pLe hd hφ hm (B := upair x w) (fun z hz => by rcases mem_upair.1 hz with rfl | rfl <;> assumption) ⟨x, mem_upair.2 (.inl rfl)⟩
  rcases mem_upair.1 hz with rfl | rfl
  · exact .inl (h1 _ (mem_upair.2 (.inr rfl)))
  · exact .inr (h1 _ (mem_upair.2 (.inl rfl)))

/-- **The relation `PLe φ m` is a prewellorder of `allR Q`**, and `app (pnm φ Q) m` is its norm. -/
theorem AD.exists_isNm_pnm (h : AD V) (hd : DCon (Rl V)) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) :
    ∃ α, IsNm (allR Q) (app (pnm φ Q) m) α ∧ ∀ x w, x ∈ allR Q → w ∈ allR Q → (PLe φ m x w ↔ app (app (pnm φ Q) m) x ⊆ app (app (pnm φ Q) m) w) := by
  obtain ⟨g, α, hg, h1⟩ := exists_norm (X := allR Q) (R := fun x w => PLe φ m x w) (fun _ _ hx hw => h.pLe_total hd hφ hm hx hw) (fun _ _ _ _ _ _ h1 h2 => h1.trans h2)
    fun B hB h0 => h.exists_least_pLe hd hφ hm hB h0
  suffices h2 : app (pnm φ Q) m = g by rw [h2]; exact ⟨α, hg, h1⟩
  rw [pnm, app_lam hm]
  refine (isFn_lam _).ext hg.2.1.isFn fun x hx => ?_
  rw [app_lam hx]
  obtain ⟨-, ⟨g', α', hg', h2, h3⟩, -⟩ := lst_spec (P := fun ξ => ∃ g α, IsNm (allR Q) g α ∧ (∀ y z, y ∈ allR Q → z ∈ allR Q → (PLe φ m y z ↔ app g y ⊆ app g z)) ∧ ξ = app g x)
    (hg.isOrd_app hx) ⟨g, α, hg, h1, rfl⟩
  rw [h3, (hg'.unique hg fun y z hy hz => (h2 y z hy hz).symm.trans (h1 y z hy hz)).1]

/-- The relation of the norm `app (pnm φ Q) m` is `PLe φ m`. -/
theorem AD.pnm_subset_iff (h : AD V) (hd : DCon (Rl V)) (hφ : IsSemiscale φ Q) (hm : m ∈ (omega : V)) (hx : x ∈ allR Q) (hw : w ∈ allR Q) :
    app (app (pnm φ Q) m) x ⊆ app (app (pnm φ Q) m) w ↔ PLe φ m x w :=
  let ⟨_, _, h1⟩ := h.exists_isNm_pnm hd hφ hm; (h1 x w hx hw).symm

end Games

/-! ### The semiscale on `allR Q` -/

/-- A sequence of ordinals that does not increase from some point on is eventually constant. -/
theorem exists_eventually_const {F : V → V} {N : V} (hF : DT fun c : Fin 1 → V => F (c 0)) (hN : N ∈ (omega : V)) (ho : ∀ i, i ∈ (omega : V) → IsOrd (F i))
    (h : ∀ i, i ∈ (omega : V) → N ⊆ i → F (succ i) ⊆ F i) : ∃ M, M ∈ (omega : V) ∧ ∀ i, i ∈ (omega : V) → M ⊆ i → F i = F M := by
  have hF' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => F (f c) := fun hf => hF.subst (t := fun _ => _) fun _ => hf
  obtain ⟨ξ, -, ⟨M, hM, hNM, rfl⟩, h1⟩ := (ho N hN).exists_least (P := fun ξ => ∃ M, M ∈ (omega : V) ∧ N ⊆ M ∧ F M = ξ) ⟨N, hN, Subset.refl N, rfl⟩
  refine ⟨M, hM, fun i hi hMi => ?_⟩
  refine omega_induction (P := fun i => M ⊆ i → F i = F M) (by prove_def) (fun h2 => ?_) (fun i hi ih h2 => ?_) hi hMi
  · rw [eq_empty_iff.2 fun z hz => notMem_empty z (h2 z hz)]
  · rcases ((isOrd_of_mem_omega hM).subset_iff (isOrd_of_mem_omega (succ_mem_omega hi))).1 h2 with h3 | h3
    · have h4 := ((isOrd_of_mem_omega hM).mem_succ_iff (isOrd_of_mem_omega hi)).1 h3
      have h5 := h i hi (Subset.trans hNM h4)
      rw [ih h4] at h5
      rcases ((ho _ (succ_mem_omega hi)).subset_iff (ho M hM)).1 h5 with h6 | h6
      · exact (h1 _ h6 ⟨_, succ_mem_omega hi, Subset.trans hNM h2, rfl⟩).elim
      · exact h6
    · rw [h3]

/-- The digits of `jn (x_i) (a_i)` converge if those of `x_i` and `a_i` do. -/
theorem convR_jn {s t x a : V} (hs : IsFunc s omega (Rl V)) (ht : IsFunc t omega (Rl V)) (hx : x ∈ Rl V) (ha : a ∈ Rl V) (h : ConvR s x) (h' : ConvR t a) :
    ConvR (lam omega fun i => jn (app s i) (app t i)) (jn x a) := fun j hj => by
  obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hj
  · obtain ⟨N, hN, h1⟩ := h k hk
    refine ⟨N, hN, fun i hi hNi => ?_⟩
    rw [app_lam hi, ← app_evn hk, ← app_evn hk, evn_jn (hs.app_mem hi) (ht.app_mem hi), evn_jn hx ha, h1 i hi hNi]
  · obtain ⟨N, hN, h1⟩ := h' k hk
    refine ⟨N, hN, fun i hi hNi => ?_⟩
    rw [app_lam hi, ← app_odd hk, ← app_odd hk, odd_jn (hs.app_mem hi) (ht.app_mem hi), odd_jn hx ha, h1 i hi hNi]

/-- **The second periodicity theorem for semiscales** (Moschovakis). Under AD and dependent choice for the reals, a semiscale on `Q` whose later functions refine the earlier ones gives a semiscale
on the set of the `x` with `jn x a ∈ Q` for all reals `a`. -/
theorem AD.isSemiscale_pnm {φ Q : V} (h : AD V) (hd : DCon (Rl V)) (hφ : IsSemiscale φ Q)
    (hr : ∀ m k u v, m ∈ (omega : V) → k ∈ (omega : V) → m ⊆ k → u ∈ Q → v ∈ Q → app (app φ k) u ⊆ app (app φ k) v → app (app φ m) u ⊆ app (app φ m) v) :
    IsSemiscale (pnm φ Q) (allR Q) where
  sub _ hx := (mem_allR.1 hx).1
  isFn m hm := let ⟨_, h1, _⟩ := h.exists_isNm_pnm hd hφ hm; h1.2.1.isFn
  isOrd m x hm hx := let ⟨_, h1, _⟩ := h.exists_isNm_pnm hd hφ hm; h1.isOrd_app hx
  lim s x hs hx hsx hc := by
    refine mem_allR.2 ⟨hx, fun a ha => ?_⟩
    have hsR : ∀ {i}, i ∈ (omega : V) → app s i ∈ Rl V := fun hi => (mem_allR.1 (hs.app_mem hi)).1
    -- a subsequence on which the norm with the number `encn a n` is constant from the place `n` on
    let C : V → V → Prop := fun n N => N ∈ (omega : V) ∧ n ⊆ N ∧ ∀ m, m ∈ succ n → ∀ i, i ∈ (omega : V) → N ⊆ i →
      app (app (pnm φ Q) (encn a m)) (app s i) = app (app (pnm φ Q) (encn a m)) (app s N)
    have hCd : ∀ {k : ℕ} {f g : (Fin k → V) → V}, DT f → DT g → DP fun c => C (f c) (g c) := fun hf hg => by prove_def
    have hCe : ∀ n, n ∈ (omega : V) → ∃ N, C n N := fun n hn => by
      refine omega_induction (P := fun n => ∃ N, C n N) (by prove_def) ?_ (fun n hn ⟨N, hN, h1, h2⟩ => ?_) hn
      · obtain ⟨N, hN, h1⟩ := hc _ (encn_mem ha empty_mem_omega)
        refine ⟨N, hN, fun z hz => (notMem_empty z hz).elim, fun m hm i hi hNi => ?_⟩
        rcases mem_succ.1 hm with hm | rfl
        · exact (notMem_empty m hm).elim
        · exact h1 i hi hNi
      · obtain ⟨K, hK, h3⟩ := hc _ (encn_mem ha (succ_mem_omega hn))
        obtain ⟨M, hM, h4, h5⟩ := exists_omega_max hN hK
        have h5 := (isOrd_of_mem_omega hM).1 K h5
        obtain ⟨M', hM', h6, h7⟩ := exists_omega_max hM (succ_mem_omega hn)
        have h7 := (isOrd_of_mem_omega hM').1 _ h7
        refine ⟨M', hM', h7, fun m hm i hi hi' => ?_⟩
        rcases mem_succ.1 hm with hm | rfl
        · rw [h2 m hm i hi (Subset.trans h4 (Subset.trans h6 hi')), h2 m hm M' hM' (Subset.trans h4 h6)]
        · rw [h3 i hi (Subset.trans h5 (Subset.trans h6 hi')), h3 M' hM' (Subset.trans h5 h6)]
    let r : V → V := fun n => lst (C n)
    have hrd : ∀ {k : ℕ} {f : (Fin k → V) → V}, DT f → DT fun c => r (f c) := fun hf => by prove_def
    have hrC : ∀ n, n ∈ (omega : V) → C n (r n) := fun n hn => by
      obtain ⟨N, hN⟩ := hCe n hn
      exact (lst_spec (P := C n) (isOrd_of_mem_omega hN.1) hN).2.1
    have hrs : ∀ n, n ∈ (omega : V) → r n ⊆ r (succ n) := fun n hn => by
      obtain ⟨h1, h2, h3⟩ := hrC _ (succ_mem_omega hn)
      exact lst_subset (P := C n) (isOrd_of_mem_omega h1) ⟨h1, Subset.trans (fun z hz => mem_succ.2 (.inl hz)) h2, fun m hm => h3 m (mem_succ.2 (.inl hm))⟩
    let y : V := lam omega fun n => app s (r n)
    have hy : ∀ {n}, n ∈ (omega : V) → app y n = app s (r n) := fun hn => app_lam hn
    have hyP : IsFunc y omega (allR Q) := (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hs.app_mem (hrC n hn).1
    have hyR : IsFunc y omega (Rl V) := hyP.isFn.isFunc fun n hn => (mem_allR.1 (hyP.app_mem hn)).1
    have hyc : ConvR y x := fun k hk => by
      obtain ⟨N, hN, h1⟩ := hsx k hk
      exact ⟨N, hN, fun i hi hNi => by rw [hy hi]; exact h1 _ (hrC i hi).1 (Subset.trans hNi (hrC i hi).2.1)⟩
    -- the second player wins the game with the number `encn a n` for the members `n + 1` and `n`
    obtain ⟨d, hdR, h1⟩ := h.exists_seq (P := fun n d => ∀ α, α ∈ Rl V → app (app φ (encn a n)) (jn (app y (succ n)) (ctn (encn a n) α)) ⊆
        app (app φ (encn a n)) (jn (app y n) (ctn (encn a n) (lip (sgc V) d α)))) fun n hn => by
      have h2 := succ_mem_omega hn
      refine (h.pnm_subset_iff hd hφ (encn_mem ha hn) (hyP.app_mem h2) (hyP.app_mem hn)).1 ?_
      rw [hy hn, hy h2, (hrC n hn).2.2 n (mem_succ.2 (.inr rfl)) _ (hrC _ h2).1 (hrs n hn)]
      exact Subset.refl _
    have hav : ∀ {n}, n ∈ (omega : V) → app a n ∈ (omega : V) := fun hn => (mem_Rl.1 ha).app_mem hn
    let F : V := lam omega fun n => lam (Rl V) fun β => app (lam (Rl V) (lip (sgc V) (app d n))) (cns (app a n) β)
    have hF : ∀ {n}, n ∈ (omega : V) → app F n = lam (Rl V) fun β => app (lam (Rl V) (lip (sgc V) (app d n))) (cns (app a n) β) := fun hn => app_lam hn
    obtain ⟨X, hX, h2⟩ := exists_fixed (F := F) fun n hn => by rw [hF hn]; exact (isSegC_sgc.isLip (hdR.app_mem hn)).isContr_cns (hav hn)
    have h3 : ∀ n, n ∈ (omega : V) → app X n = lip (sgc V) (app d n) (cns (app a n) (app X (succ n))) := fun n hn => by
      have h4 := hX.app_mem (succ_mem_omega hn)
      rw [h2 n hn, hF hn, app_lam h4, app_lam (cns_mem (hav hn) h4)]
    let b : V := lam omega fun n => ctn (encn a n) (app X n)
    have hb : ∀ {n}, n ∈ (omega : V) → app b n = ctn (encn a n) (app X n) := fun hn => app_lam hn
    have hbR : IsFunc b omega (Rl V) := (isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact ctn_mem (encn_mem ha hn) (hX.app_mem hn)
    have hbc : ConvR b a := fun k hk => ⟨succ k, succ_mem_omega hk, fun i hi hki => by
      have h4 : k ∈ i := hki k (mem_succ.2 (.inr rfl))
      have h5 := ctn_spec ha hi (hX.app_mem hi)
      rw [hb hi, ← (mem_Rl.1 h5.1).app_rst (mem_omega_subset hi) h4, h5.2.1, (mem_Rl.1 ha).app_rst (mem_omega_subset hi) h4]⟩
    have hstep : ∀ n, n ∈ (omega : V) → app (app φ (encn a n)) (jn (app y (succ n)) (app b (succ n))) ⊆ app (app φ (encn a n)) (jn (app y n) (app b n)) := fun n hn => by
      have h4 := hX.app_mem (succ_mem_omega hn)
      have h5 := h1 n hn _ (cns_mem (hav hn) h4)
      rwa [← h3 n hn, ← ctn_succ ha hn h4, ← hb hn, ← hb (succ_mem_omega hn)] at h5
    have hQ : ∀ {n}, n ∈ (omega : V) → jn (app y n) (app b n) ∈ Q := fun hn => (mem_allR.1 (hyP.app_mem hn)).2 _ (hbR.app_mem hn)
    refine hφ.lim (lam omega fun n => jn (app y n) (app b n)) _ ((isFn_lam _).isFunc fun n hn => by rw [app_lam hn]; exact hQ hn) (jn_mem hx ha) (convR_jn hyR hbR hx ha hyc hbc) fun m hm => ?_
    obtain ⟨M, hM, h4⟩ := exists_eventually_const (F := fun n => app (app φ m) (jn (app y n) (app b n))) (by prove_def) hm (fun n hn => hφ.isOrd m _ hm (hQ hn)) fun n hn hmn =>
      hr m _ _ _ hm (encn_mem ha hn) (Subset.trans hmn (subset_encn ha hn)) (hQ (succ_mem_omega hn)) (hQ hn) (hstep n hn)
    exact ⟨M, hM, fun i hi hMi => by rw [app_lam hi, app_lam hM]; exact h4 i hi hMi⟩

/-! ### Closure under the quantifiers over the reals -/

/-- **The Suslin sets are closed under universal quantification over the reals**, under AD and dependent choice for the reals. -/
theorem AD.isSuslin_all {E : V} (h : AD V) (hd : DCon (Rl V)) (hE : IsSuslin E) : IsSuslin (sep (Rl V) fun x => ∀ a, a ∈ Rl V → jn x a ∈ E) := by
  obtain ⟨T, l, hl, -, rfl⟩ := hE
  exact (h.isSemiscale_pnm hd (isSemiscale_tsc hl) fun _ _ _ _ hm hk hmk hu hv => tsc_mono hl hm hk hmk hu hv).isSuslin h.ccRl

/-- The Suslin and co-Suslin sets are closed under existential quantification over the reals. -/
theorem AD.scs_ex {E : V} (h : AD V) (hd : DCon (Rl V)) (hE : SCS E) : SCS (sep (Rl V) fun x => ∃ a, a ∈ Rl V ∧ jn x a ∈ E) := by
  refine ⟨hE.1.ex, ?_⟩
  rw [show Rl V \ sep (Rl V) (fun x => ∃ a, a ∈ Rl V ∧ jn x a ∈ E) = sep (Rl V) fun x => ∀ a, a ∈ Rl V → jn x a ∈ Rl V \ E from SetModel.ext fun x => ?_]
  · exact h.isSuslin_all hd hE.2
  · rw [mem_sdiff, mem_sep, mem_sep]
    exact ⟨fun ⟨hx, h1⟩ => ⟨hx, fun a ha => mem_sdiff.2 ⟨jn_mem hx ha, fun h2 => h1 ⟨hx, a, ha, h2⟩⟩⟩, fun ⟨hx, h1⟩ => ⟨hx, fun ⟨_, a, ha, h2⟩ => (mem_sdiff.1 (h1 a ha)).2 h2⟩⟩

/-- The Suslin and co-Suslin sets are closed under universal quantification over the reals. -/
theorem AD.scs_all {E : V} (h : AD V) (hd : DCon (Rl V)) (hE : SCS E) : SCS (sep (Rl V) fun x => ∀ a, a ∈ Rl V → jn x a ∈ E) := by
  refine ⟨h.isSuslin_all hd hE.1, ?_⟩
  rw [show Rl V \ sep (Rl V) (fun x => ∀ a, a ∈ Rl V → jn x a ∈ E) = sep (Rl V) fun x => ∃ a, a ∈ Rl V ∧ jn x a ∈ Rl V \ E from SetModel.ext fun x => ?_]
  · exact hE.2.ex
  · rw [mem_sdiff, mem_sep, mem_sep]
    constructor
    · rintro ⟨hx, h1⟩
      refine ⟨hx, by_contra fun h2 => h1 ⟨hx, fun a ha => by_contra fun h3 => h2 ⟨a, ha, mem_sdiff.2 ⟨jn_mem hx ha, h3⟩⟩⟩⟩
    · exact fun ⟨hx, a, ha, h1⟩ => ⟨hx, fun h2 => (mem_sdiff.1 h1).2 (h2.2 a ha)⟩

/-- **The Suslin and co-Suslin sets form a class that is closed under real formulas**, under AD and dependent choice for the reals. -/
theorem AD.isRealClass_SCS (h : AD V) (hd : DCon (Rl V)) : IsRealClass (SCS (V := V)) := SetModel.isRealClass_SCS fun _ hE => h.scs_ex hd hE

end SetModel
