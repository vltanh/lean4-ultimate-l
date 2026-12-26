module

public import UltimateL.Basic.HODWoodin.ConeDeterminacy
public import UltimateL.Basic.Determinacy.CodingLemma

/-!
# The cardinal successor of the reals of a degree is inaccessible

`V` is a model of ZF and AD, `q` is a finite sequence of `Y`-degrees, `H_d` is the model of the degree `d`, `Θ_d` is the cardinal successor of the reals of `H_d`, and `K_p` is the model of
the sets that are hereditarily ordinal definable from `Y` and `p = q ⌢ d`.

* `AD.cn_exists_cds`: for a cone, every subset in `K_p` of a nonempty ordinal `η ∈ Θ_d` has a code by a real of `H_d`, in the sense of the coding lemma in `H_d` for the surjection
  `srj Y d η` of the reals onto `η`.
* `AD.cn_isInacc_ThD`: `Θ_d` is inaccessible in `K_p`, for a cone.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Sections 3 and 5.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Inaccessibility in an inner model -/

/-- The inclusion of a transitive class in a larger class. -/
def clsEmb {V : Type u} [L.Structure V] {N M : V → Prop} (h : ∀ z, N z → M z) (htr : ∀ x y, N x → y ∈ x → N y) : EndEmb (classSub N) (classSub M) where
  toFun z := ⟨z, h z z.2⟩
  mem_iff' x y := by
    have h1 : (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
    rw [← h1, ← SetModel.coe_mem_coe]
  inj _ _ h := Subtype.ext (congrArg (fun z : classSub M => (z : V)) h)
  exists_eq' x u hu := ⟨⟨u, htr _ _ x.2 (SetModel.coe_mem_coe.2 hu)⟩, rfl⟩

@[simp] theorem coe_clsEmb {V : Type u} [L.Structure V] {N M : V → Prop} (h : ∀ z, N z → M z) (htr : ∀ x y, N x → y ∈ x → N y) (z : classSub N) :
    ((clsEmb h htr z : classSub M) : V) = z := rfl

/-- If in a model of ZFC with an inner model of ZFC the power set in the inner model of each nonempty ordinal below the cardinal successor of the reals is no larger than the set of the
reals, then this cardinal is inaccessible in the inner model. -/
theorem EndEmb.isInacc_of_leC {K H : Type u} [L.Structure K] [L.Structure H] [IsZFC K] [IsZFC H] (e : EndEmb K H) {θ : K} (hθ : e θ = sR H)
    (h : ∀ η, η ∈ θ → η ≠ ∅ → e (power η) ≼ᶜ Rl H) : IsInacc θ := by
  have hs := smallCard_sR (W := H)
  rw [← hθ] at hs
  have hO := e.isOrd_iff.1 hs.isOrd
  refine ⟨⟨e.isLim_iff.1 hs.1.1, fun α hα f hf => ?_⟩, ?_, fun α hα => ?_⟩
  · obtain ⟨β, hβ, h1⟩ := hs.1.2 (e α) (e.mem_iff.2 hα) (e f) (e.isFunc_iff.2 hf)
    obtain ⟨β, hβ', rfl⟩ := e.mem_map.1 hβ
    exact ⟨β, hβ', fun ξ hξ => e.mem_iff.1 (by rw [e.map_app]; exact h1 _ (e.mem_iff.2 hξ))⟩
  · refine e.mem_iff.1 ?_
    rw [e.map_omega]; exact hs.2.1
  · have h1 : succ α ∈ θ := e.mem_iff.1 (by rw [e.map_succ]; exact hs.succ_mem (e.mem_iff.2 hα))
    obtain ⟨c, hc, h2, h3⟩ := exists_card (power (succ α))
    have h4 : power α ≼ᶜ c := (leC_of_subset fun x hx => mem_power.2 (fun z hz => mem_succ.2 (.inl (mem_power.1 hx z hz)))).trans h2
    rcases hc.1.mem_or_subset hO with h5 | h5
    · exact ⟨c, h5, h4⟩
    · have h6 : sR H ≼ᶜ Rl H := hθ ▸ ((e.leC (leC_of_subset h5)).trans (e.leC h3)).trans (h _ h1 (nonempty_iff.2 ⟨α, mem_succ.2 (.inr rfl)⟩))
      exact (mem_irrefl _ (mem_sR.2 ⟨isOrd_sR, h6⟩)).elim

section

variable {V : Type u} [L.Structure V] [IsZF V] {Y q d η : V}

/-! ### Codes of the subsets of the ordinals below `Θ_d` -/

theorem HY.psnd {z : V} (hz : HY Y d z) : HY Y d (psnd z) := by
  have h := (HY.emb Y d).map_psnd ⟨z, hz⟩
  exact h ▸ (SetModel.psnd (⟨z, hz⟩ : classSub (HY Y d))).2

/-- The surjection of the reals of `H_d` onto `η`. -/
noncomputable def srjF (Y d η : V) : V := lam (Rd Y d) (srj Y d η)

@[defn] protected theorem DT.srjF {n : ℕ} {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => srjF (f c) (g c) (h c) := by
  unfold SetModel.srjF; prove_def

@[defnu] protected theorem UT.srjF {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => srjF (f A c) (g A c) (h A c) := by
  unfold SetModel.srjF; prove_up

theorem HY.srjF (hd : d ∈ 𝔻 Y) (hη : η ∈ SetModel.ThD Y d) (h0 : η ≠ ∅) : HY Y d (srjF Y d η) := by
  obtain ⟨x, hx, -, rfl⟩ := exists_mem_of_mem_𝔻 hd
  have h1 := (isOrd_ThD Y _).mem hη
  refine .of_subset hx (IsOD.op₃ (F := fun _ Y d η => SetModel.srjF Y d η) (by prove_up) (DY.base Y x) (isOD_dgr Y x) (.ord h1)) fun u hu => ?_
  obtain ⟨y, hy, rfl⟩ := (mem_lam).1 hu
  exact ((mem_Rd.1 hy).2).opair (HY.ord Y _ (h1.mem (srj_mem hd hη h0 hy)))

/-- The set `S` has a code by a real: `cds η π e = S`. -/
def HasCds (A : ZModel.{u}) (c : Fin 3 → A) : Prop := ∃ e, e ∈ Rl A ∧ cds (c 0) (c 1) e = c 2

theorem UP.hasCds : UP HasCds.{u} := by unfold HasCds; prove_up

/-- The payoff of the game of the coding lemma for the subset `S` of `η` and the surjection `π` of the reals onto `η`. -/
noncomputable def cdP (A : ZModel.{u}) (c : Fin 3 → A) : A := cdO (Rl A) (c 0) (c 1) (cdZ (Rl A) (c 1) (c 2))

theorem UT.cdP : UT cdP.{u} := by unfold SetModel.cdP; prove_up

/-- **The coding lemma in the model of a degree.** For a cone, each subset in `K_{q ⌢ d}` of a nonempty ordinal `η ∈ Θ_d` has a code by a real of `H_d`. -/
theorem AD.cn_exists_cds (h : AD V) (hq : q ∈ FinSeq (𝔻 Y)) : Cn (DY Y) fun x => ∀ η S, η ∈ ThD Y (dgr Y x) → η ≠ ∅ → S ⊆ η →
    HD (opair Y (snoc q (dgr Y x))) S → relP (HY Y (dgr Y x)) HasCds ![η, srjF Y (dgr Y x) η, S] := by
  let Q : V → V → Prop := fun d z => pfst z ∈ ThD Y d ∧ pfst z ≠ ∅ ∧ psnd z ⊆ pfst z ∧ ¬ relP (HY Y d) HasCds ![pfst z, srjF Y d (pfst z), psnd z]
  have hQ : DP fun c : Fin 2 → V => Q (c 0) (c 1) := by
    refine .and (by prove_def) (.and (by prove_def) (.and (by prove_def) (.not (.relP_HY UP.hasCds (by prove_def) (by prove_def) fun i => ?_))))
    fin_cases i <;> [exact .pfst (.var 1); exact .srjF (by prove_def) (.var 0) (.pfst (.var 1)); exact .psnd (.var 1)]
  have hD := isDegree_DY Y
  rcases h.least_family q (Y := Y) hQ with h1 | h1
  · refine h1.mono fun x _ h2 η S hη h0 hS hK => ?_
    by_contra h3
    refine h2 (opair η S) (SetModel.HD.opair (.ord ((isOrd_ThD Y _).mem hη)) hK) ?_
    simp only [Q, pfst_opair, psnd_opair]
    exact ⟨hη, h0, hS, h3⟩
  · exfalso
    let z : V → V := leastK Y q Q
    have hz : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => z (f c) := fun {n f} hf =>
      .leastK (by prove_def) (by prove_def) hf (hQ.comp₂ (.var _) (.var _))
    let A : V → V := fun d => relT (HY Y d) cdP ![pfst (z d), srjF Y d (pfst (z d)), psnd (z d)]
    have hA : DT fun c : Fin 1 → V => A (c 0) := by
      refine .relT_HY UT.cdP (by prove_def) (.var 0) fun i => ?_
      fin_cases i <;> [exact .pfst (hz (.var 0)); exact .srjF (by prove_def) (.var 0) (.pfst (hz (.var 0))); exact .psnd (hz (.var 0))]
    have h2 : ∀ x, x ∈ Rl V → Q (dgr Y x) (z (dgr Y x)) → HY Y (dgr Y x) (z (dgr Y x)) →
        ∀ i, HY Y (dgr Y x) (![pfst (z (dgr Y x)), srjF Y (dgr Y x) (pfst (z (dgr Y x))), psnd (z (dgr Y x))] i) := fun x hx h3 h4 i => by
      have h5 := HY.ord Y (dgr Y x) ((isOrd_ThD Y _).mem h3.1)
      fin_cases i
      · exact h5
      · exact .srjF (dgr_mem hx) h3.1 h3.2.1
      · exact h4.psnd
    have h3 := h1.and hD (cn_K_sub_H hq)
    have h4 := h.cone_det (Y := Y) (A := A) (h3.mono fun x hx ⟨⟨h4, h5⟩, h6⟩ => relT_mem (h2 x hx h5 (h6 _ h4))) hA
    obtain ⟨x, hx, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := Cn.exists hD (h3.and hD h4)
    have h9 := h2 x hx h6 (h7 _ h5)
    obtain ⟨h10, h11⟩ := h8
    refine h6.2.2.2 ⟨h9, ?_⟩
    let e := HY.emb Y (dgr Y x)
    have hdd := dgr_mem (Y := Y) hx
    have h12 : (⟨A (dgr Y x), h10 0⟩ : classSub (HY Y (dgr Y x))) = cdP ⟨classSub (HY Y (dgr Y x))⟩ fun i => ⟨_, h9 i⟩ := Subtype.ext (relT_of (F := cdP) h9)
    have h13 : CDet (⟨A (dgr Y x), h10 0⟩ : classSub (HY Y (dgr Y x))) := h11
    rw [h12] at h13
    have hR := coe_Rl_HY Y (dgr Y x)
    have hπ : IsFunc (⟨_, h9 1⟩ : classSub (HY Y (dgr Y x))) (Rl _) ⟨_, h9 0⟩ := by
      refine e.isFunc_iff.1 ?_
      change IsFunc (srjF Y (dgr Y x) (pfst (z (dgr Y x)))) ((Rl (classSub (HY Y (dgr Y x))) : classSub _) : V) (pfst (z (dgr Y x)))
      rw [hR]
      exact (isFn_lam _).isFunc fun y hy => by rw [app_lam hy]; exact srj_mem hdd h6.1 h6.2.1 hy
    refine SetModel.exists_cds (Subset.refl _) (e.isOrd_iff.1 ((isOrd_ThD Y _).mem h6.1)) hπ (fun β hβ => ?_) (e.subset_iff.1 h6.2.2.1) h13
    obtain ⟨y, hy, h14⟩ := srj_surj hdd h6.1 (e.mem_iff.2 hβ)
    rw [← hR] at hy
    obtain ⟨y, hy', rfl⟩ := e.mem_map.1 hy
    refine ⟨y, hy', e.eq_iff.1 ?_⟩
    rw [e.map_app, ← h14]
    exact app_lam (hR ▸ hy)

/-- **`Θ_d` is inaccessible in `K_p`**, for `p = q ⌢ d` and a cone. -/
theorem AD.cn_isInacc_ThD (h : AD V) (hq : q ∈ FinSeq (𝔻 Y)) :
    Cn (DY Y) fun x => relP (HD (opair Y (snoc q (dgr Y x)))) (fun _ (c : Fin 1 → _) => IsInacc (c 0)) ![ThD Y (dgr Y x)] := by
  refine ((h.cn_exists_cds hq).and (isDegree_DY Y) (cn_K_sub_H hq)).mono fun x hx ⟨h1, h2⟩ => ?_
  have hΘ := isOrd_ThD Y (dgr Y x)
  refine ⟨fun i => by fin_cases i; exact .ord hΘ, ?_⟩
  let e : EndEmb (HM (opair Y (snoc q (dgr Y x)))) (classSub (HY Y (dgr Y x))) := clsEmb h2 fun _ _ h hy => h.mem hy
  refine e.isInacc_of_leC (θ := ⟨ThD Y (dgr Y x), .ord hΘ⟩) (Subtype.ext (ThD_eq Y (dgr Y x))) fun η hη h0 => ?_
  have h0' : (η : V) ≠ ∅ := fun h3 => h0 (by
    have h4 := (HM.emb (opair Y (snoc q (dgr Y x)))).map_empty
    rw [← h3] at h4; exact ((HM.emb (opair Y (snoc q (dgr Y x)))).inj h4).symm)
  have hη' : (η : V) ∈ ThD Y (dgr Y x) := SetModel.coe_mem_coe.2 hη
  have h4 := HY.srjF (dgr_mem hx) hη' h0'
  refine leC_of_surj (F := fun c => cds (e η) ⟨_, h4⟩ c) fun S hS => ?_
  obtain ⟨S, hS', rfl⟩ := e.mem_map.1 hS
  obtain ⟨h5, c, hc, h6⟩ := h1 η S hη' h0' ((HM.emb _).subset_iff.2 (mem_power.1 hS')) S.2
  exact ⟨c, hc, h6⟩

end

end SetModel
