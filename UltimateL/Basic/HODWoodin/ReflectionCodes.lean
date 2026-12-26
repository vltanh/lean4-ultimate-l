module

public import UltimateL.Basic.HODWoodin.ReflectionFunction

/-!
# Codes of functions on the reflection ordinal

The least stages of the true statements about reals are cofinal in the ordinal `κ` of `ReflectionFunction`. With the surjections of the reals onto the ordinals below
`Θ` they give a set `X` of reals and a function `q` from `X` onto `κ` such that the relations "`q u = ξ`" and "`u ∈ X` and `q u ⊆ ξ`" are `Δ₁` for `ξ ∈ κ`. By the coding
lemma each function from `κ` to `κ` with a determined coding game is `Δ₁` on `κ`, with a real parameter. So such functions, and the subsets of `κ`, can be used in the
statements that reflect to almost all `d ∈ κ`.

## Main results

* `qd Θ S`, `qpi Θ S`: the set `X` and the function `q`. `isFunc_qpi`, `exists_qpi`: `q` maps `X` onto `κ`.
* `fn_of_cDet`: if the game with the payoff `qPay Θ S g` is determined, then `g : κ → κ` is `Δ₁` on `κ`.
* `dl_of_cDet`: if the game with the payoff `qPay Θ S (chi κ G)` is determined, then `G ⊆ κ` is `Δ₁` on `κ`.

## References

* [KW] P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory, Sections 4 and 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n k : ℕ}

section Defs

variable [IsZF V]

/-- The stage `γ` is the least one that satisfies some statement about a real. -/
def IsGz (S γ : V) : Prop := ∃ z, z ∈ Rl V ∧ Wt S γ z ∅ ∅ ∧ ∀ β, β ∈ γ → ¬ Wt S β z ∅ ∅

@[defn] protected theorem DP.isGz {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsGz (f c) (g c) := by unfold SetModel.IsGz; prove_def

/-- The least stage of this kind above `x`. -/
noncomputable def bbo (S x : V) : V := lst fun γ => x ∈ γ ∧ IsGz S γ

@[defn] protected theorem DT.bbo {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => bbo (f c) (g c) := by unfold SetModel.bbo; prove_def

/-- The real `u` is a code of the ordinal `x`: its first half is a statement with the least stage `bbo S x`, and its second half is mapped to `x` by the surjection onto this stage. -/
def Qr (S u x : V) : Prop := Wt S (bbo S x) (evn u) ∅ ∅ ∧ (∀ β, β ∈ bbo S x → ¬ Wt S β (evn u) ∅ ∅) ∧ pv S (bbo S x) (odd u) = x

@[defn] protected theorem DP.qr {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Qr (f c) (g c) (h c) := by
  unfold SetModel.Qr; prove_def

/-- The set of the codes of the ordinals below `κ`. -/
noncomputable def qd (Θ S : V) : V := sep (Rl V) fun u => ∃ x, x ∈ kp Θ S ∧ Qr S u x

@[defn] protected theorem DT.qd {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => qd (f c) (g c) := by unfold SetModel.qd; prove_def

/-- The ordinal with a given code. -/
noncomputable def qpi (Θ S : V) : V := lam (qd Θ S) fun u => pv S (gz Θ S (evn u)) (odd u)

@[defn] protected theorem DT.qpi {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => qpi (f c) (g c) := by unfold SetModel.qpi; prove_def

/-- The set of the pairs of codes of `x` and of `g x`. -/
noncomputable def qZ (Θ S g : V) : V := sep (Rl V) fun p => odd p ∈ qd Θ S ∧ app (qpi Θ S) (odd p) = app g (app (qpi Θ S) (evn p))

@[defn] protected theorem DT.qZ {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => qZ (f c) (g c) (h c) := by
  unfold SetModel.qZ; prove_def

/-- The payoff of the coding game for the function `g`. -/
noncomputable def qPay (Θ S g : V) : V := cdO (qd Θ S) (kp Θ S) (qpi Θ S) (qZ Θ S g)

@[defn] protected theorem DT.qPay {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => qPay (f c) (g c) (h c) := by
  unfold SetModel.qPay; prove_def

/-- The function on `K` with the value `∅` at the elements of `G`, and `1` at the other elements. -/
noncomputable def chi (K G : V) : V := lam K fun x => sep (num 1) fun _ => x ∉ G

@[defn] protected theorem DT.chi {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => chi (f c) (g c) := by unfold SetModel.chi; prove_def

theorem mem_qd {Θ S u : V} : u ∈ qd Θ S ↔ u ∈ Rl V ∧ ∃ x, x ∈ kp Θ S ∧ Qr S u x := mem_sep

theorem mem_qZ {Θ S g p : V} : p ∈ qZ Θ S g ↔ p ∈ Rl V ∧ odd p ∈ qd Θ S ∧ app (qpi Θ S) (odd p) = app g (app (qpi Θ S) (evn p)) := mem_sep

theorem qd_subset (Θ S : V) : qd Θ S ⊆ Rl V := fun _ h => (mem_qd.1 h).1

end Defs

section Uniform

variable {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UP.isGz (hf : UT f) (hg : UT g) : UP fun A c => IsGz (f A c) (g A c) := by unfold SetModel.IsGz; prove_up

@[defnu] protected theorem UT.bbo (hf : UT f) (hg : UT g) : UT fun A c => bbo (f A c) (g A c) := by unfold SetModel.bbo; prove_up

@[defnu] protected theorem UP.qr (hf : UT f) (hg : UT g) (hh : UT h) : UP fun A c => Qr (f A c) (g A c) (h A c) := by unfold SetModel.Qr; prove_up

@[defnu] protected theorem UT.qd (hf : UT f) (hg : UT g) : UT fun A c => qd (f A c) (g A c) := by unfold SetModel.qd; prove_up

@[defnu] protected theorem UT.qpi (hf : UT f) (hg : UT g) : UT fun A c => qpi (f A c) (g A c) := by unfold SetModel.qpi; prove_up

@[defnu] protected theorem UT.qZ (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => qZ (f A c) (g A c) (h A c) := by unfold SetModel.qZ; prove_up

@[defnu] protected theorem UT.qPay (hf : UT f) (hg : UT g) (hh : UT h) : UT fun A c => qPay (f A c) (g A c) (h A c) := by unfold SetModel.qPay; prove_up

@[defnu] protected theorem UT.chi (hf : UT f) (hg : UT g) : UT fun A c => chi (f A c) (g A c) := by unfold SetModel.chi; prove_up

end Uniform

section Codes

variable [IsZFC V] {Θ S : V} (D : Dat Θ S)

include D

theorem isGz_gz {z : V} (hz : z ∈ Rl V) (h : Tr Θ S z ∅ ∅) : IsGz S (gz Θ S z) := ⟨z, hz, (gz_spec D h).2⟩

theorem bbo_spec {x : V} (hx : x ∈ kp Θ S) : bbo S x ∈ kp Θ S ∧ x ∈ bbo S x ∧ IsGz S (bbo S x) ∧ ∀ β, β ∈ bbo S x → x ∈ β → ¬ IsGz S β := by
  obtain ⟨z, ⟨hz, h1⟩, h2⟩ := mem_kp.1 hx
  have hO := (isStg_kp D).isOrd
  have h3 := gz_mem_kp D hz h1
  obtain ⟨h4, ⟨h5, h6⟩, h7⟩ := lst_spec (P := fun γ => x ∈ γ ∧ IsGz S γ) (hO.mem h3) ⟨h2, isGz_gz D hz h1⟩
  refine ⟨?_, h5, h6, fun β hβ h8 h9 => h7 β hβ ⟨h8, h9⟩⟩
  exact h4.mem_of_subset_of_mem hO (lst_subset (P := fun γ => x ∈ γ ∧ IsGz S γ) (hO.mem h3) ⟨h2, isGz_gz D hz h1⟩) h3

theorem bbo_mem {x : V} (hx : x ∈ kp Θ S) : bbo S x ∈ Θ := D.card.isOrd.trans (bbo_spec D hx).1 (kp_mem D)

theorem Qr.spec {u x : V} (hx : x ∈ kp Θ S) (h : Qr S u x) : Tr Θ S (evn u) ∅ ∅ ∧ gz Θ S (evn u) = bbo S x ∧ pv S (gz Θ S (evn u)) (odd u) = x := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : Tr Θ S (evn u) ∅ ∅ := ⟨_, bbo_mem D hx, h1⟩
  have h5 : gz Θ S (evn u) = bbo S x := by
    refine Subset.antisymm (gz_subset D (bbo_mem D hx) h1) ?_
    exact ((gz_spec D h4).2.1.1.isOrd.mem_or_subset h1.1.isOrd).resolve_left fun h => h2 _ h (gz_spec D h4).2.1
  exact ⟨h4, h5, h5 ▸ h3⟩

theorem exists_qr {x : V} (hx : x ∈ kp Θ S) : ∃ u, u ∈ qd Θ S ∧ Qr S u x := by
  obtain ⟨-, h1, ⟨z, hz, h2, h3⟩, -⟩ := bbo_spec D hx
  obtain ⟨y, hy, h4⟩ := D.onto _ (bbo_mem D hx) x h1
  have h5 : Qr S (jn z y) x := by unfold Qr; rw [evn_jn hz hy, odd_jn hz hy]; exact ⟨h2, h3, h4⟩
  exact ⟨_, mem_qd.2 ⟨jn_mem hz hy, x, hx, h5⟩, h5⟩

theorem app_qpi_iff {u x : V} (hu : u ∈ qd Θ S) (hx : x ∈ kp Θ S) : app (qpi Θ S) u = x ↔ Qr S u x := by
  obtain ⟨-, y, hy, h⟩ := mem_qd.1 hu
  have h1 : app (qpi Θ S) u = y := by rw [qpi, app_lam hu]; exact (h.spec D hy).2.2
  constructor
  · rintro rfl; rwa [h1]
  · intro h2; rw [qpi, app_lam hu]; exact (h2.spec D hx).2.2

theorem isFunc_qpi : IsFunc (qpi Θ S) (qd Θ S) (kp Θ S) := (isFn_lam _).isFunc fun u hu => by
  obtain ⟨-, y, hy, h⟩ := mem_qd.1 hu
  rw [app_lam hu, (h.spec D hy).2.2]; exact hy

theorem exists_qpi {x : V} (hx : x ∈ kp Θ S) : ∃ u, u ∈ qd Θ S ∧ app (qpi Θ S) u = x :=
  let ⟨u, hu, h⟩ := exists_qr D hx; ⟨u, hu, (app_qpi_iff D hu hx).2 h⟩

/-! ### The relations of codes are `Δ₁` -/

theorem dl_isGz {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f) : Dl Θ S M fun c => IsGz S (f c) :=
  Dl.comp₁ D (P := IsGz S) (N := fun _ => True) (.bex D (.reals D) (fun _ _ _ => D.real) (.and D (.wt D (.var D 0) (.var D 1) (.empty D) (.empty D))
    (.ball D (.var D 0) (fun _ hc h => D.sizeLt (D.ord_mem h.2.1.isOrd (hc 0))) (.not (.wt D (.var D 2) (.var D 1) (.empty D) (.empty D)))))) hf fun _ _ _ => trivial

theorem fn_bbo {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f) (hM : ∀ c, Tpl Θ c → M c → f c ∈ kp Θ S) : Fn Θ S M fun c => bbo S (f c) := by
  refine Fn.comp₁ D (F := bbo S) (N := fun x => x ∈ kp Θ S) (.of_graph (G := fun c => IsGz S (c 1) ∧ c 0 ∈ c 1 ∧ ∀ β, β ∈ c 1 → c 0 ∈ β → ¬ IsGz S β)
    (fun c _ h => ord_mem_Vs (Fn.isLim D) (bbo_mem D h)) (.of_dl (.and D (dl_isGz D (.var D 1)) (.and D (.mem D (.var D 0) (.var D 1))
      (.ball D (.var D 1) (fun _ hc h => D.sizeLt (D.ord_mem (let ⟨_, _, h, _⟩ := h.1.2; h.1.isOrd) (hc 1))) (.imp D (.mem D (.var D 0) (.var D 2)) (.not (dl_isGz D (.var D 2)))))))) 
      fun c y _ hy h => ?_) hf hM
  change _ ↔ IsGz S y ∧ c 0 ∈ y ∧ ∀ β, β ∈ y → c 0 ∈ β → ¬ IsGz S β
  obtain ⟨-, h1, h2, h3⟩ := bbo_spec D h
  constructor
  · rintro rfl; exact ⟨h2, h1, h3⟩
  · rintro ⟨h4, h5, h6⟩
    have hO : ∀ {γ : V}, IsGz S γ → IsOrd γ := fun ⟨_, _, h, _⟩ => h.1.isOrd
    exact ((hO h4).trichotomy (hO h2)).elim (fun h7 => (h3 _ h7 h5 h4).elim) fun h7 => h7.elim id fun h7 => (h6 _ h7 h1 h2).elim

theorem dl_qr {M : (Fin k → V) → Prop} {f g : (Fin k → V) → V} (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ Rl V ∧ g c ∈ kp Θ S) :
    Dl Θ S M fun c => Qr S (f c) (g c) := by
  have h1 : ∀ {j : ℕ} {M : (Fin j → V) → Prop} {i : Fin j}, (∀ c, M c → c i ∈ kp Θ S) → Fn Θ S M fun c => bbo S (c i) := fun h => fn_bbo D (.var D _) fun c _ hc => h c hc
  refine Dl.comp₂ D (P := Qr S) (N := fun u x => u ∈ Rl V ∧ x ∈ kp Θ S) ?_ hf hg hM
  refine .and D (.wt D (fn_bbo D (.var D 1) fun _ _ h => h.2) (.evn D (.var D 0) fun _ _ h => h.1) (.empty D) (.empty D)) (.and D
    (.ball D (fn_bbo D (.var D 1) fun _ _ h => h.1.2) (fun _ _ h => D.sizeLt (bbo_mem D h.1.2)) (.not (.wt D (.var D 2) (.evn D (.var D 0) fun _ _ h => h.1.1.1) (.empty D) (.empty D))))
    (.eq D (.pv D (fn_bbo D (.var D 1) fun _ _ h => h.1.1.2) (.odd D (.var D 0) fun _ _ h => h.1.1.1) fun _ _ h => ⟨bbo_mem D h.1.1.2, odd_mem h.1.1.1⟩) (.var D 1)))

theorem fib_qpi {x : V} (hx : x ∈ kp Θ S) : fib (qd Θ S) (qpi Θ S) x = sep (Rl V) fun u => Qr S u x := SetModel.ext fun u => by
  rw [mem_fib, mem_sep]
  exact ⟨fun h => ⟨qd_subset _ _ _ h.1, (app_qpi_iff D h.1 hx).1 h.2⟩, fun h => have h1 := mem_qd.2 ⟨h.1, x, hx, h.2⟩; ⟨h1, (app_qpi_iff D h1 hx).2 h.2⟩⟩

theorem abv_qpi {x : V} (hx : x ∈ kp Θ S) : abv (qd Θ S) (qpi Θ S) x = sep (Rl V) fun u => ∀ y, y ∈ succ x → ¬ Qr S u y := SetModel.ext fun u => by
  have hO := (isStg_kp D).isOrd
  rw [mem_abv, mem_sep]
  refine and_congr_right fun hu => ?_
  constructor
  · rintro (h | h) y hy h1
    · exact h (mem_qd.2 ⟨hu, y, hO.trans hy ((isStg_kp D).isLim.2.2 _ hx), h1⟩)
    · have hy' := hO.trans hy ((isStg_kp D).isLim.2.2 _ hx)
      rw [(app_qpi_iff D (mem_qd.2 ⟨hu, y, hy', h1⟩) hy').2 h1] at h
      rcases mem_succ.1 hy with h2 | rfl
      · exact mem_irrefl _ ((hO.mem hy').trans h2 h)
      · exact mem_irrefl _ h
  · intro h
    by_cases h1 : u ∈ qd Θ S
    · refine .inr (by_contra fun h2 => ?_)
      have h3 := (isFunc_qpi D).app_mem h1
      refine h _ ?_ ((app_qpi_iff D h1 h3).1 rfl)
      exact ((hO.mem h3).mem_succ_iff (hO.mem hx)).2 (((hO.mem hx).mem_or_subset (hO.mem h3)).resolve_left h2)
    · exact .inl h1

theorem dl_abv : Dl Θ S (fun c : Fin 2 → V => c 0 ∈ kp Θ S ∧ c 1 ∈ Rl V) fun c => ∀ y, y ∈ succ (c 0) → ¬ Qr S (c 1) y := by
  have hO := (isStg_kp D).isOrd
  refine .ball D (.succ D (.var D 0)) (fun _ _ h => D.sizeLt (D.card.succ_mem (D.card.isOrd.trans h.1 (kp_mem D)))) (.not ?_)
  exact dl_qr D (f := fun c : Fin 3 → V => c 1) (g := fun c => c 2) (.var D 1) (.var D 2) fun _ _ h => ⟨h.1.2, hO.trans h.2 ((isStg_kp D).isLim.2.2 _ h.1.1)⟩

/-- The set of the reals with the code `e` relative to the codes of `x` and the codes above `x` is `Δ₁` for `x ∈ κ`. -/
theorem dl_uk {M : (Fin k → V) → Prop} {f g : (Fin k → V) → V} {e : V} (he : e ∈ Rl V) (hf : Fn Θ S M f) (hg : Fn Θ S M g) (hM : ∀ c, Tpl Θ c → M c → f c ∈ kp Θ S) :
    Dl Θ S M fun c => g c ∈ Uc (fib (qd Θ S) (qpi Θ S) (f c)) (abv (qd Θ S) (qpi Θ S) (f c)) e := by
  refine Dl.comp₂ D (P := fun x p => p ∈ Uc (fib (qd Θ S) (qpi Θ S) x) (abv (qd Θ S) (qpi Θ S) x) e) (N := fun x _ => x ∈ kp Θ S) ?_ hf hg hM
  refine .uc D (f := fun c => fib (qd Θ S) (qpi Θ S) (c 0)) (g := fun c => abv (qd Θ S) (qpi Θ S) (c 0)) (h := fun _ => e) (i := fun c => c 1) ?_ ?_ (.real D he) (.var D 1)
    fun _ _ _ => ⟨Subset.trans (fib_subset _ _ _) (qd_subset _ _), abv_subset _ _ _, he⟩
  · exact (Fn.sep D (R := fun c u => Qr S u (c 0)) (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def)
      (dl_qr D (f := fun c : Fin 3 → V => c 2) (g := fun c => c 0) (.var D 2) (.var D 0) fun _ _ h => ⟨h.2, h.1⟩)).congr fun c _ h => fib_qpi D h
  · have h1 : Dl Θ S (fun c : Fin 3 → V => c 0 ∈ kp Θ S ∧ c 2 ∈ Rl V) fun c => ∀ y, y ∈ succ (c 0) → ¬ Qr S (c 2) y :=
      Dl.comp₂ D (P := fun x u => ∀ y, y ∈ succ x → ¬ Qr S u y) (N := fun x u => x ∈ kp Θ S ∧ u ∈ Rl V) (dl_abv D) (.var D 0) (.var D 2) fun _ _ h => h
    exact (Fn.sep D (R := fun c u => ∀ y, y ∈ succ (c 0) → ¬ Qr S u y) (.reals D) (fun _ _ _ => D.real) (fun c => by prove_def) h1).congr fun c _ h => abv_qpi D h

/-- **Functions on `κ` as parameters.** If the coding game for `g : κ → κ` is determined, then `g` is `Δ₁` on `κ`. -/
theorem fn_of_cDet {g : V} (hg : IsFunc g (kp Θ S) (kp Θ S)) (hdet : CDet (qPay Θ S g)) {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ kp Θ S) : Fn Θ S M fun c => app g (f c) := by
  have hO := (isStg_kp D).isOrd
  have hπ := isFunc_qpi D
  obtain ⟨e, he, h1⟩ := coding (qd_subset Θ S) hO (fun p hp => (mem_qZ.1 hp).1) hdet
  have h2 : ∀ {x p : V}, x ∈ kp Θ S → p ∈ Uc (fib (qd Θ S) (qpi Θ S) x) (abv (qd Θ S) (qpi Θ S) x) e → odd p ∈ qd Θ S ∧ app (qpi Θ S) (odd p) = app g x := fun hx hp => by
    obtain ⟨h3, h4⟩ := (h1 _ hx).1 _ hp
    obtain ⟨-, h5, h6⟩ := mem_qZ.1 h3
    exact ⟨h5, by rw [h6, (mem_fib.1 h4).2]⟩
  have h3 : ∀ {u : V}, u ∈ qd Θ S → Tr Θ S (evn u) ∅ ∅ ∧ app (qpi Θ S) u = pv S (gz Θ S (evn u)) (odd u) := fun hu => by
    obtain ⟨-, y, hy, h⟩ := mem_qd.1 hu
    exact ⟨(h.spec D hy).1, by rw [qpi, app_lam hu]⟩
  refine Fn.comp₁ D (F := app g) (N := fun x => x ∈ kp Θ S) (.of_graph (G := fun c => ∃ p, p ∈ Rl V ∧ p ∈ Uc (fib (qd Θ S) (qpi Θ S) (c 0)) (abv (qd Θ S) (qpi Θ S) (c 0)) e ∧
    c 1 = pv S (gz Θ S (evn (odd p))) (odd (odd p))) (fun c _ h => ord_mem_Vs (Fn.isLim D) (D.card.isOrd.trans (hg.app_mem h) (kp_mem D)))
      (.bex D (.reals D) (.and D (.of_dl (dl_uk D he (.var D 0) (.var D 2) fun _ _ h => h.1)) (.of_dl (.eq D (.var D 1)
        (.pv D (fn_gz D (.evn D (.odd D (.var D 2) fun _ _ h => h.1.2) fun _ _ h => odd_mem h.1.2) fun _ _ h => (h3 (h2 h.1.1 h.2).1).1)
          (.odd D (.odd D (.var D 2) fun _ _ h => h.1.2) fun _ _ h => odd_mem h.1.2) fun _ _ h => ⟨(gz_spec D (h3 (h2 h.1.1 h.2).1).1).1, odd_mem (odd_mem h.1.2)⟩)))))
      fun c y _ _ h => ?_) hf hM
  change _ ↔ ∃ p, p ∈ Rl V ∧ p ∈ Uc (fib (qd Θ S) (qpi Θ S) (c 0)) (abv (qd Θ S) (qpi Θ S) (c 0)) e ∧ y = pv S (gz Θ S (evn (odd p))) (odd (odd p))
  constructor
  · rintro rfl
    obtain ⟨u, hu, h4⟩ := exists_qpi D h
    obtain ⟨v, hv, h5⟩ := exists_qpi D (hg.app_mem h)
    have hu' := qd_subset _ _ _ hu
    have hv' := qd_subset _ _ _ hv
    obtain ⟨p, hp⟩ := (h1 _ h).2 ⟨jn u v, mem_qZ.2 ⟨jn_mem hu' hv', by rwa [odd_jn hu' hv'], by rw [odd_jn hu' hv', evn_jn hu' hv', h4, h5]⟩, by
      rw [evn_jn hu' hv']; exact mem_fib.2 ⟨hu, h4⟩⟩
    obtain ⟨h6, h7⟩ := h2 h hp
    exact ⟨p, Uc_subset _ _ _ _ hp, hp, by rw [← h7, (h3 h6).2]⟩
  · rintro ⟨p, -, hp, rfl⟩
    obtain ⟨h6, h7⟩ := h2 h hp
    rw [← (h3 h6).2, h7]

omit D [IsZFC V] in
theorem mem_app_chi [IsZF V] {K G x z : V} (hx : x ∈ K) : z ∈ app (chi K G) x ↔ z = ∅ ∧ x ∉ G := by
  rw [chi, app_lam hx, mem_sep, num, mem_succ, num]
  simp [notMem_empty]

omit D [IsZFC V] in
theorem app_chi [IsZF V] {K G x : V} (hx : x ∈ K) : app (chi K G) x = ∅ ↔ x ∈ G := by
  constructor
  · intro h
    by_contra h1
    have h2 : (∅ : V) ∈ app (chi K G) x := (mem_app_chi hx).2 ⟨rfl, h1⟩
    rw [h] at h2; exact notMem_empty _ h2
  · intro h
    exact SetModel.ext fun z => ⟨fun hz => (((mem_app_chi hx).1 hz).2 h).elim, fun hz => (notMem_empty _ hz).elim⟩

theorem isFunc_chi (G : V) : IsFunc (chi (kp Θ S) G) (kp Θ S) (kp Θ S) := (isFn_lam _).isFunc fun x hx => by
  have hs := isStg_kp D
  have h0 : (∅ : V) ∈ kp Θ S := hs.isOrd.trans empty_mem_omega hs.2.1
  change app (chi (kp Θ S) G) x ∈ kp Θ S
  by_cases h : x ∈ G
  · rwa [(app_chi hx).2 h]
  · rw [show app (chi (kp Θ S) G) x = succ ∅ from SetModel.ext fun z => by rw [mem_app_chi hx, mem_succ]; simp [h, notMem_empty] ]
    exact hs.isLim.2.2 _ h0

/-- **Subsets of `κ` as parameters.** If the coding game for the characteristic function of `G ⊆ κ` is determined, then `G` is `Δ₁` on `κ`. -/
theorem dl_of_cDet {G : V} (hdet : CDet (qPay Θ S (chi (kp Θ S) G))) {M : (Fin k → V) → Prop} {f : (Fin k → V) → V} (hf : Fn Θ S M f)
    (hM : ∀ c, Tpl Θ c → M c → f c ∈ kp Θ S) : Dl Θ S M fun c => f c ∈ G :=
  (Dl.eq D (fn_of_cDet D (isFunc_chi D G) hdet hf hM) (.empty D)).congr fun c hc h => (app_chi (hM c hc h)).symm

end Codes

end SetModel
