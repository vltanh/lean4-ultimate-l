module

public import UltimateL.Basic.Suslin.PointedTrees
public import UltimateL.Basic.Reflection.CompareTrees

/-!
# The real of a generic filter of pointed trees

The conditions are the sets of branches of the pointed trees, ordered by inclusion. The properties of this family that are used are collected in the structure `IsPFam 𝔹`: below each member and
above each real there is a member; a function to `ω` is constant, and a function to the ordinals is invariant under equality of degrees, on a member below a given one.

* `ptB V`: the family of the sets of branches of the pointed trees. `AD.isPFam_ptB`: it has these properties under AD. `EndEmb.map_ptB`: it is the same in all models with the same reals.
* `famF 𝔹`: the forcing notion. `IsFamGen 𝔹 H`: the class `H` of members of `𝔹` is a filter that meets all definable dense classes.
* `xgen g`: the real whose digit `k` is the value that the digit `k` has at all members of some element of `g`.
* `IsRGen.tvD_xgen`: **the truth lemma for the reals computed from the generic real**. Let `tvD x i` be the real with the number `i` in the list of the reals computed from `x`. Each digit of
  `tvD (xgen g) i` is the value of this digit of `tvD x i` at all members `x` of some element of `g`.
* `IsFamGen.isRGen`: the set of the images of the conditions in a generic filter satisfies the assumptions of the truth lemma.
* `IsFamGen.exists_tvD_xgen_eq`, `IsFamGen.exists_forall_tvD_eq`: every real of the ground model is computed from the generic real, and if `tvD (xgen g) i = y` is in the ground model, then `tvD x i = y` for all
  members `x` of some condition in the filter.

## References

* P. B. Larson, *Extensions of the axiom of determinacy*, 2023, Section 9.
* J. R. Steel, *The derived model theorem*, Section 7.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

/-! ### The family of the pointed trees -/

section Family

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

variable (V) in
/-- The sets of branches of the pointed trees. -/
noncomputable def ptB : V := repl (sep (Rl V) IsPointed) br

@[defn] protected theorem DT.ptB : DT fun _ : Fin n → V => ptB V := .const _

@[defnu] protected theorem UT.ptB : UT.{u} fun A (_ : Fin n → A) => ptB A := by unfold SetModel.ptB; prove_up

/-- The properties of the family of the sets of branches of pointed trees that are used. -/
structure IsPFam (𝔹 : V) : Prop where
  nonempty : ∃ b, b ∈ 𝔹
  sub : ∀ b, b ∈ 𝔹 → b ⊆ Rl V
  ne : ∀ b, b ∈ 𝔹 → ∃ x, x ∈ b
  above : ∀ b y, b ∈ 𝔹 → y ∈ Rl V → ∃ c, c ∈ 𝔹 ∧ c ⊆ b ∧ ∀ x, x ∈ c → Dg y x
  piece : ∀ b f, b ∈ 𝔹 → (∀ x, x ∈ b → app f x ∈ (omega : V)) → ∃ c, c ∈ 𝔹 ∧ c ⊆ b ∧ ∃ m, ∀ x, x ∈ c → app f x = m
  inv : ∀ b f, b ∈ 𝔹 → (∀ x, x ∈ b → IsOrd (app f x)) → ∃ c, c ∈ 𝔹 ∧ c ⊆ b ∧ ∀ x y, x ∈ c → y ∈ c → Dg x y → Dg y x → app f x = app f y

theorem mem_ptB {b : V} : b ∈ ptB V ↔ ∃ p, IsPointed p ∧ b = br p := by
  rw [ptB, mem_repl]
  exact exists_congr fun p => and_congr_left fun _ => by rw [mem_sep]; exact and_iff_right_of_imp fun h => h.1.mem

/-- **The sets of branches of the pointed trees have the required properties** under AD. -/
theorem AD.isPFam_ptB (h : AD V) : IsPFam (ptB V) where
  nonempty := by
    obtain ⟨p, hp, -⟩ := h.exists_pointed (Subset.refl (Rl V)) fun z hz => ⟨z, hz, .refl z⟩
    exact ⟨_, mem_ptB.2 ⟨p, hp, rfl⟩⟩
  sub b hb := by obtain ⟨p, -, rfl⟩ := mem_ptB.1 hb; exact br_subset
  ne b hb := by
    obtain ⟨p, hp, rfl⟩ := mem_ptB.1 hb
    obtain ⟨x, hx, -⟩ := hp.cofinal (cstR_mem empty_mem_omega)
    exact ⟨x, hx⟩
  above b y hb hy := by
    obtain ⟨p, hp, rfl⟩ := mem_ptB.1 hb
    obtain ⟨q, hq, h1, h2⟩ := hp.exists_above h hy
    exact ⟨_, mem_ptB.2 ⟨q, hq, rfl⟩, h1, h2⟩
  piece b f hb hf := by
    obtain ⟨p, hp, rfl⟩ := mem_ptB.1 hb
    obtain ⟨q, m, -, hq, h1, h2⟩ := hp.exists_piece h (P := fun m x => app f x = m) fun x hx => ⟨_, hf x hx, rfl⟩
    exact ⟨_, mem_ptB.2 ⟨q, hq, rfl⟩, h1, m, h2⟩
  inv b f hb hf := by
    obtain ⟨p, hp, rfl⟩ := mem_ptB.1 hb
    obtain ⟨q, hq, h1, h2⟩ := hp.exists_invariant h hf
    exact ⟨_, mem_ptB.2 ⟨q, hq, rfl⟩, h1, h2⟩

namespace IsPFam

variable {𝔹 b y m : V} (h : IsPFam 𝔹)

include h

theorem cofinal (hb : b ∈ 𝔹) (hy : y ∈ Rl V) : ∃ x, x ∈ b ∧ Dg y x := by
  obtain ⟨c, hc, h1, h2⟩ := h.above b y hb hy
  obtain ⟨x, hx⟩ := h.ne c hc
  exact ⟨x, h1 x hx, h2 x hx⟩

/-- A definable function to `ω` is constant on a smaller member. -/
theorem exists_const (hb : b ∈ 𝔹) {F : V → V} (hF : ∀ x, x ∈ b → F x ∈ (omega : V)) (hd : DT fun c : Fin 1 → V => F (c 0) := by prove_def) :
    ∃ c, c ∈ 𝔹 ∧ c ⊆ b ∧ ∃ m, ∀ x, x ∈ c → F x = m := by
  obtain ⟨c, hc, h1, m, h2⟩ := h.piece b (lam b F) hb fun x hx => by rw [app_lam hx]; exact hF x hx
  exact ⟨c, hc, h1, m, fun x hx => by rw [← h2 x hx, app_lam (h1 x hx)]⟩

/-- A definable property holds on a smaller member, or fails on a smaller member. -/
theorem dich (hb : b ∈ 𝔹) {P : V → Prop} (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) :
    ∃ c, c ∈ 𝔹 ∧ c ⊆ b ∧ ((∀ x, x ∈ c → P x) ∨ ∀ x, x ∈ c → ¬ P x) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hd hf
  have h2 : ∀ x : V, (∅ : V) ∈ sep (succ ∅) (fun _ => P x) ↔ P x := fun x => by rw [mem_sep]; exact and_iff_right (mem_succ.2 (.inr rfl))
  have h3 : ∀ x : V, sep (succ (∅ : V)) (fun _ => P x) ∈ (omega : V) := fun x => by
    by_cases hx : P x
    · rw [show sep (succ (∅ : V)) (fun _ => P x) = succ ∅ from SetModel.ext fun z => by rw [mem_sep]; exact and_iff_left hx]; exact succ_mem_omega empty_mem_omega
    · rw [show sep (succ (∅ : V)) (fun _ => P x) = ∅ from eq_empty_iff.2 fun z hz => hx ((mem_sep).1 hz).2]; exact empty_mem_omega
  obtain ⟨c, hc, h1, m, h4⟩ := h.exists_const hb (F := fun x => sep (succ (∅ : V)) fun _ => P x) (fun x _ => h3 x) (by prove_def)
  refine ⟨c, hc, h1, ?_⟩
  by_cases hm : (∅ : V) ∈ m
  · exact .inl fun x hx => (h2 x).1 (by rw [h4 x hx]; exact hm)
  · exact .inr fun x hx hP => hm (by rw [← h4 x hx]; exact (h2 x).2 hP)

/-- Below a member there is one contained in a given cone set. -/
theorem exists_of_cn (hb : b ∈ 𝔹) {P : V → Prop} (hP : Cn Dg P) : ∃ c, c ∈ 𝔹 ∧ c ⊆ b ∧ ∀ x, x ∈ c → P x := by
  obtain ⟨r, hr, h1⟩ := hP
  obtain ⟨c, hc, h2, h3⟩ := h.above b r hb hr
  exact ⟨c, hc, h2, fun x hx => h1 x (h.sub c hc x hx) (h3 x hx)⟩

/-- A degree invariant property that holds on a member holds on a cone. -/
theorem cn_of (hAD : AD V) (hb : b ∈ 𝔹) {P : V → Prop} (hP : ∀ x, x ∈ b → P x) (hinv : ∀ x y, x ∈ Rl V → y ∈ Rl V → Dg x y → Dg y x → P x → P y)
    (hd : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : Cn Dg P := by
  rcases Cn.dich hAD isDegree_Dg hinv hd with h1 | h1
  · exact h1
  · obtain ⟨c, hc, h2, h3⟩ := h.exists_of_cn hb h1
    obtain ⟨x, hx⟩ := h.ne c hc
    exact (h3 x hx (hP x (h2 x hx))).elim

end IsPFam

end Family

/-- **The family of the pointed trees is the same in all models with the same reals.** -/
theorem EndEmb.map_ptB {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U) (hR : e (Rl W) = Rl U) : e (ptB W) = ptB U :=
  e.eq_of fun b => by
    rw [mem_ptB]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h1 := hp.1.mem
      rw [← hR] at h1
      obtain ⟨p, -, rfl⟩ := e.mem_map.1 h1
      exact ⟨br p, mem_ptB.2 ⟨p, (e.isPointed_iff hR).1 hp, rfl⟩, (e.map_br hR p).symm⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨p, hp, rfl⟩ := mem_ptB.1 hb
      exact ⟨e p, (e.isPointed_iff hR).2 hp, e.map_br hR p⟩

/-! ### The generic real -/

section Xgen

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ} {g b k m i x : V}

/-- The real whose digit `k` is the value that the digit `k` has at all members of some element of `g`. -/
noncomputable def xgen (g : V) : V := lam omega fun k => sUnion (sep omega fun m => ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app x k = m)

@[defn] protected theorem DT.xgen {f : (Fin n → V) → V} (hf : DT f) : DT fun c => xgen (f c) := by unfold SetModel.xgen; prove_def

@[defnu] protected theorem UT.xgen {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => xgen (f A c) := by unfold SetModel.xgen; prove_up

/-- The elements of `g` are nonempty sets of reals, two of them contain a third one, and the values of some functions to `ω` are constant on elements of `g`: the digits, and for reals `c` and `w`
computed from `x` the number of digits of `w` that `c` needs for its digit `k`, together with the entry of `c` for these digits. -/
structure IsRGen (g : V) : Prop where
  nonempty : ∃ b, b ∈ g
  sub : ∀ b, b ∈ g → b ⊆ Rl V
  ne : ∀ b, b ∈ g → ∃ x, x ∈ b
  dir : ∀ b c, b ∈ g → c ∈ g → ∃ d, d ∈ g ∧ d ⊆ b ∧ d ⊆ c
  dig : ∀ k, k ∈ (omega : V) → ∃ b m, b ∈ g ∧ ∀ x, x ∈ b → app x k = m
  dcd : ∀ m i k, m ∈ (omega : V) → i ∈ (omega : V) → k ∈ (omega : V) → ∃ b l r, b ∈ g ∧ ∀ x, x ∈ b → dcd (tvD x m) (tvD x i) k = l ∧ app (tvD x m) (pr k (encn (tvD x i) l)) = r

namespace IsRGen

variable (h : IsRGen g)

include h

theorem app_xgen (hb : b ∈ g) (hk : k ∈ (omega : V)) (hx : ∀ x, x ∈ b → app x k = m) : app (xgen g) k = m := by
  have hm : ∀ {c m'}, c ∈ g → (∀ x, x ∈ c → app x k = m') → m' ∈ (omega : V) ∧ m' = m := fun {c m'} hc h1 => by
    obtain ⟨d, hd, h2, h3⟩ := h.dir b c hb hc
    obtain ⟨x, hx'⟩ := h.ne d hd
    have h4 := h1 x (h3 x hx')
    exact ⟨h4 ▸ (mem_Rl.1 (h.sub c hc x (h3 x hx'))).app_mem hk, by rw [← h4, hx x (h2 x hx')]⟩
  rw [xgen, app_lam hk]
  exact sUnion_sep_omega_eq (P := fun m => ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app x k = m) (hm hb hx).1 ⟨b, hb, hx⟩ fun v ⟨c, hc, h1⟩ => (hm hc h1).2

/-- Each digit of the generic real is the digit of all members of some element of `g`. -/
theorem exists_digit (hk : k ∈ (omega : V)) : ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app x k = app (xgen g) k := by
  obtain ⟨b, m, hb, h1⟩ := h.dig k hk
  exact ⟨b, hb, fun x hx => by rw [h1 x hx, h.app_xgen hb hk h1]⟩

theorem xgen_mem : xgen g ∈ Rl V := by
  have h1 : IsFn (xgen g) omega := isFn_lam _
  refine mem_Rl.2 (h1.isFunc fun k hk => ?_)
  obtain ⟨b, hb, h1⟩ := h.exists_digit hk
  obtain ⟨x, hx⟩ := h.ne b hb
  rw [← h1 x hx]
  exact (mem_Rl.1 (h.sub b hb x hx)).app_mem hk

/-- Finitely many properties that hold on elements of `g` hold together on an element of `g`. -/
theorem exists_all {P : V → V → Prop} (hk : k ∈ (omega : V)) (hP : ∀ l, l ∈ k → ∃ b, b ∈ g ∧ ∀ x, x ∈ b → P l x)
    (hd : DP fun c : Fin 2 → V => P (c 0) (c 1) := by prove_def) : ∃ b, b ∈ g ∧ ∀ l x, l ∈ k → x ∈ b → P l x := by
  have hd' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hd hf hg
  refine omega_induction (P := fun j => j ⊆ k → ∃ b, b ∈ g ∧ ∀ l x, l ∈ j → x ∈ b → P l x) (by prove_def) (fun _ => ?_) (fun j _ ih hjk => ?_) hk (Subset.refl k)
  · obtain ⟨b, hb⟩ := h.nonempty
    exact ⟨b, hb, fun l _ hl => (notMem_empty l hl).elim⟩
  · obtain ⟨b, hb, h1⟩ := ih fun z hz => hjk z (mem_succ.2 (.inl hz))
    obtain ⟨c, hc, h2⟩ := hP j (hjk j (mem_succ.2 (.inr rfl)))
    obtain ⟨d, hd, h3, h4⟩ := h.dir b c hb hc
    refine ⟨d, hd, fun l x hl hx => ?_⟩
    rcases mem_succ.1 hl with hl | rfl
    · exact h1 l x hl (h3 x hx)
    · exact h2 x (h4 x hx)

/-- The step for the application of a code. -/
theorem exists_cf (hm : m ∈ (omega : V)) (hi : i ∈ (omega : V)) (h1 : ∀ k, k ∈ (omega : V) → ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app (tvD x m) k = app (tvD (xgen g) m) k)
    (h2 : ∀ k, k ∈ (omega : V) → ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app (tvD x i) k = app (tvD (xgen g) i) k) (hk : k ∈ (omega : V)) :
    ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app (cf (tvD x m) (tvD x i)) k = app (cf (tvD (xgen g) m) (tvD (xgen g) i)) k := by
  have hG := h.xgen_mem
  have hGi := tvD_mem hG hi
  -- the entries for the first digits agree on an element of `g`
  have key : ∀ l, l ∈ (omega : V) → ∃ b, b ∈ g ∧ ∀ j x, j ∈ succ l → x ∈ b → app (tvD x m) (pr k (encn (tvD x i) j)) = app (tvD (xgen g) m) (pr k (encn (tvD (xgen g) i) j)) :=
    fun l hl => by
      have hj : ∀ {j}, j ∈ succ l → j ∈ (omega : V) := fun hj => isOrd_omega.trans hj (succ_mem_omega hl)
      obtain ⟨b, hb, h3⟩ := h.exists_all (P := fun j x => app (tvD x i) j = app (tvD (xgen g) i) j) hl fun j hj => h2 j (isOrd_omega.trans hj hl)
      obtain ⟨c, hc, h4⟩ := h.exists_all (P := fun j x => app (tvD x m) (pr k (encn (tvD (xgen g) i) j)) = app (tvD (xgen g) m) (pr k (encn (tvD (xgen g) i) j)))
        (succ_mem_omega hl) fun j hj' => h1 _ (pr_mem hk (encn_mem hGi (hj hj')))
      obtain ⟨d, hd, h5, h6⟩ := h.dir b c hb hc
      refine ⟨d, hd, fun j x hj' hx => ?_⟩
      have h7 : encn (tvD x i) j = encn (tvD (xgen g) i) j := encn_congr' (hj hj') fun a ha => by
        rcases mem_succ.1 hj' with h8 | rfl
        · exact h3 a x ((isOrd_of_mem_omega hl).trans ha h8) (h5 x hx)
        · exact h3 a x ha (h5 x hx)
      rw [h7]; exact h4 j x hj' (h6 x hx)
  have hs0 : sUnion (∅ : V) = ∅ := eq_empty_iff.2 fun z hz => let ⟨y, hy, _⟩ := mem_sUnion.1 hz; notMem_empty y hy
  have hds : ∀ {c w l : V}, l ∈ (omega : V) → app c (pr k (encn w l)) ≠ ∅ → app c (pr k (encn w (SetModel.dcd c w k))) ≠ ∅ := fun {c w l} hl h3 =>
    (lst_spec (P := fun n => n ∈ (omega : V) ∧ app c (pr k (encn w n)) ≠ ∅) (isOrd_of_mem_omega hl) ⟨hl, h3⟩ (by prove_def)).2.1.2
  have hdl : ∀ {c w l : V}, l ∈ SetModel.dcd c w k → app c (pr k (encn w l)) = ∅ := fun {c w l} hl => by
    by_contra h3
    have hl' := isOrd_omega.trans hl (dcd_mem c w k)
    exact (lst_spec (P := fun n => n ∈ (omega : V) ∧ app c (pr k (encn w n)) ≠ ∅) (isOrd_of_mem_omega hl') ⟨hl', h3⟩ (by prove_def)).2.2 l hl ⟨hl', h3⟩
  obtain ⟨b, l, r, hb, h3⟩ := h.dcd m i k hm hi hk
  obtain ⟨x₀, hx₀⟩ := h.ne b hb
  have hl : l ∈ (omega : V) := (h3 x₀ hx₀).1 ▸ dcd_mem _ _ _
  by_cases hr : r = ∅
  · -- there is no entry
    have h4 : app (cf (tvD (xgen g) m) (tvD (xgen g) i)) k = ∅ := by
      rw [app_cf hk]
      by_contra h5
      have hl' := dcd_mem (tvD (xgen g) m) (tvD (xgen g) i) k
      obtain ⟨c, hc, h6⟩ := key _ hl'
      obtain ⟨d, hd, h7, h8⟩ := h.dir b c hb hc
      obtain ⟨x, hx⟩ := h.ne d hd
      have h9 := h6 _ x (mem_succ.2 (.inr rfl)) (h8 x hx)
      have h10 : app (tvD x m) (pr k (encn (tvD x i) (SetModel.dcd (tvD x m) (tvD x i) k))) ≠ ∅ := hds hl' fun h10 => h5 (by rw [← h9, h10, hs0])
      rw [(h3 x (h7 x hx)).1, (h3 x (h7 x hx)).2] at h10
      exact h10 hr
    exact ⟨b, hb, fun x hx => by rw [h4, app_cf hk, (h3 x hx).1, (h3 x hx).2, hr, hs0]⟩
  · obtain ⟨c, hc, h4⟩ := key l hl
    obtain ⟨d, hd, h5, h6⟩ := h.dir b c hb hc
    refine ⟨d, hd, fun x hx => ?_⟩
    have h7 := h4 l x (mem_succ.2 (.inr rfl)) (h6 x hx)
    obtain ⟨h8, h9⟩ := h3 x (h5 x hx)
    rw [h9] at h7
    have h10 : SetModel.dcd (tvD (xgen g) m) (tvD (xgen g) i) k = l := by
      have hO := isOrd_of_mem_omega (dcd_mem (tvD (xgen g) m) (tvD (xgen g) i) k)
      rcases hO.trichotomy (isOrd_of_mem_omega hl) with h10 | h10 | h10
      · have h11 : app (tvD (xgen g) m) (pr k (encn (tvD (xgen g) i) (SetModel.dcd (tvD (xgen g) m) (tvD (xgen g) i) k))) ≠ ∅ := hds hl (h7 ▸ hr)
        rw [← h4 _ x (mem_succ.2 (.inl h10)) (h6 x hx)] at h11
        exact (h11 (hdl (h8.symm ▸ h10))).elim
      · exact h10
      · exact (hr (h7.trans (hdl h10))).elim
    rw [app_cf hk, app_cf hk, h8, h9, h10, h7]

/-- **The truth lemma for the reals computed from the generic real**: each digit of the real with the number `i` in the list of `xgen g` is the digit of the real with the number `i` in the list of
`x`, for all members `x` of some element of `g`. -/
theorem tvD_xgen (hi : i ∈ (omega : V)) : ∀ k, k ∈ (omega : V) → ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app (tvD x i) k = app (tvD (xgen g) i) k := by
  have hG := h.xgen_mem
  refine tvD_induction (P := fun i => ∀ k, k ∈ (omega : V) → ∃ b, b ∈ g ∧ ∀ x, x ∈ b → app (tvD x i) k = app (tvD (xgen g) i) k) (fun i _ h1 k hk => ?_)
    (fun j m i hj hm hi h1 h2 k hk => ?_) hi
  · obtain ⟨b, hb, h2⟩ := h.exists_digit hk
    exact ⟨b, hb, fun x hx => by rw [tvD_of_not _ h1, tvD_of_not _ h1, h2 x hx]⟩
  · simp only [tvD_pr _ hj hm hi, opnD]
    split_ifs
    · obtain ⟨b, hb, h3⟩ := h1 _ (dbl_mem hk)
      exact ⟨b, hb, fun x hx => by rw [app_evn hk, app_evn hk, h3 x hx]⟩
    · obtain ⟨b, hb, h3⟩ := h1 _ (succ_mem_omega (dbl_mem hk))
      exact ⟨b, hb, fun x hx => by rw [app_odd hk, app_odd hk, h3 x hx]⟩
    · obtain ⟨l, hl, rfl | rfl⟩ := dbl_cases hk
      · obtain ⟨b, hb, h3⟩ := h1 l hl
        exact ⟨b, hb, fun x hx => by
          rw [app_jn_dbl (tvD_mem (h.sub b hb x hx) hm) (tvD_mem (h.sub b hb x hx) hi) hl, app_jn_dbl (tvD_mem hG hm) (tvD_mem hG hi) hl, h3 x hx]⟩
      · obtain ⟨b, hb, h3⟩ := h2 l hl
        exact ⟨b, hb, fun x hx => by
          rw [app_jn_succ_dbl (tvD_mem (h.sub b hb x hx) hm) (tvD_mem (h.sub b hb x hx) hi) hl, app_jn_succ_dbl (tvD_mem hG hm) (tvD_mem hG hi) hl, h3 x hx]⟩
    · exact h.exists_cf hm hi h1 h2 hk

end IsRGen

end Xgen

/-! ### Generic filters of the family -/

section FamGen

variable {Q : Type u} [L.Structure Q] [IsZF Q] {n : ℕ}

/-- The inclusion relation of the family `𝔹`. -/
noncomputable def famR (𝔹 : Q) : Q := sep (prod 𝔹 𝔹) fun z => pfst z ⊆ psnd z

@[defn] protected theorem DT.famR {f : (Fin n → Q) → Q} (hf : DT f) : DT fun c => famR (f c) := by unfold SetModel.famR; prove_def

@[defnu] protected theorem UT.famR {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) : UT fun A c => famR (f A c) := by unfold SetModel.famR; prove_up

theorem le_famR {𝔹 q p : Q} : Le 𝔹 (famR 𝔹) q p ↔ q ∈ 𝔹 ∧ p ∈ 𝔹 ∧ q ⊆ p := by
  rw [Le, famR, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, ⟨h1, h2⟩, h3⟩⟩

/-- The forcing notion of a family of sets, ordered by inclusion. -/
noncomputable def famF (𝔹 : Q) (h : ∃ b, b ∈ 𝔹) : ForcingNotion Q where
  P := 𝔹
  R := famR 𝔹
  isPoset := ⟨h, fun p hp => le_famR.2 ⟨hp, hp, Subset.refl _⟩, fun p q r h h' => by
    obtain ⟨h1, -, h2⟩ := le_famR.1 h
    obtain ⟨-, h3, h4⟩ := le_famR.1 h'
    exact le_famR.2 ⟨h1, h3, Subset.trans h2 h4⟩⟩

/-- The class `H` of members of the family `𝔹` is a filter that meets all definable classes that are dense below one of its elements. -/
structure IsFamGen (𝔹 : Q) (H : Set Q) : Prop where
  nonempty : ∃ b, b ∈ H
  mem : ∀ b, b ∈ H → b ∈ 𝔹
  up : ∀ b c, b ∈ H → c ∈ 𝔹 → b ⊆ c → c ∈ H
  dir : ∀ b c, b ∈ H → c ∈ H → ∃ d, d ∈ H ∧ d ⊆ b ∧ d ⊆ c
  meets : ∀ (D : Q → Prop) (_ : DP fun c : Fin 1 → Q => D (c 0)) (b : Q), b ∈ H → (∀ c, c ∈ 𝔹 → c ⊆ b → ∃ d, d ∈ 𝔹 ∧ d ⊆ c ∧ D d) → ∃ d, d ∈ H ∧ d ⊆ b ∧ D d

theorem Generic.isFamGen {𝔹 : Q} {h : ∃ b, b ∈ 𝔹} (G : Generic (famF 𝔹 h)) : IsFamGen 𝔹 G.carrier where
  nonempty := G.exists_mem
  mem _ hb := G.mem_P hb
  up _ _ hb hc hbc := G.up hb (le_famR.2 ⟨G.mem_P hb, hc, hbc⟩)
  dir _ _ hb hc := by
    obtain ⟨d, hd, h1, h2⟩ := G.dir hb hc
    exact ⟨d, hd, (le_famR.1 h1).2.2, (le_famR.1 h2).2.2⟩
  meets D hD b hb h1 := by
    obtain ⟨d, hd, h2, h3⟩ := G.meets_below hD hb fun q hq => by
      obtain ⟨hq, -, hqb⟩ := le_famR.1 hq
      obtain ⟨d, hd, h2, h3⟩ := h1 q hq hqb
      exact ⟨d, le_famR.2 ⟨hd, hq, h2⟩, h3⟩
    exact ⟨d, hd, (le_famR.1 h2).2.2, h3⟩

namespace IsFamGen

variable {𝔹 b k m i y : Q} {H : Set Q} (hH : IsFamGen 𝔹 H) (hB : IsPFam 𝔹)

include hH hB

/-- A definable function to `ω` is constant on an element of the filter. -/
theorem exists_const (hb : b ∈ H) {F : Q → Q} (hF : ∀ x, x ∈ b → F x ∈ (omega : Q)) (hd : DT fun c : Fin 1 → Q => F (c 0) := by prove_def) :
    ∃ c, c ∈ H ∧ c ⊆ b ∧ ∃ m, ∀ x, x ∈ c → F x = m := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → Q) → Q}, DT f → DT fun c => F (f c) := fun hf => hd.subst (t := fun _ => _) fun _ => hf
  exact hH.meets (fun c => ∃ m, ∀ x, x ∈ c → F x = m) (by prove_def) b hb fun c hc hcb => hB.exists_const hc (fun x hx => hF x (hcb x hx)) hd

/-- A definable property is decided by an element of the filter. -/
theorem dich (hb : b ∈ H) {P : Q → Prop} (hd : DP fun c : Fin 1 → Q => P (c 0) := by prove_def) :
    ∃ c, c ∈ H ∧ c ⊆ b ∧ ((∀ x, x ∈ c → P x) ∨ ∀ x, x ∈ c → ¬ P x) := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → Q) → Q}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hd hf
  exact hH.meets (fun c => (∀ x, x ∈ c → P x) ∨ ∀ x, x ∈ c → ¬ P x) (by prove_def) b hb fun c hc _ => hB.dich hc hd

/-- A cone contains an element of the filter. -/
theorem exists_of_cn (hb : b ∈ H) {P : Q → Prop} (hP : Cn Dg P) (hd : DP fun c : Fin 1 → Q => P (c 0) := by prove_def) : ∃ c, c ∈ H ∧ c ⊆ b ∧ ∀ x, x ∈ c → P x := by
  have hd' : ∀ {n : ℕ} {f : (Fin n → Q) → Q}, DT f → DP fun c => P (f c) := fun hf => DP.comp₁ hd hf
  exact hH.meets (fun c => ∀ x, x ∈ c → P x) (by prove_def) b hb fun c hc _ => hB.exists_of_cn hc hP

/-- A real `y` of the model is the real with one number `i` in the lists of all members of some element of the filter. -/
theorem exists_tvD_eq (hb : b ∈ H) (hy : y ∈ Rl Q) : ∃ c i, c ∈ H ∧ c ⊆ b ∧ i ∈ (omega : Q) ∧ ∀ x, x ∈ c → tvD x i = y := by
  obtain ⟨c, hc, h1, h2⟩ := hH.exists_of_cn hB hb (cn_cone (D := Dg) hy)
  have h3 : ∀ x, x ∈ c → (lst fun t => t ∈ (omega : Q) ∧ y = tvD x t) ∈ (omega : Q) ∧ y = tvD x (lst fun t => t ∈ (omega : Q) ∧ y = tvD x t) := fun x hx => by
    obtain ⟨t, ht, h3⟩ := h2 x hx
    exact (lst_spec (P := fun t => t ∈ (omega : Q) ∧ y = tvD x t) (isOrd_of_mem_omega ht) ⟨ht, h3⟩ (by prove_def)).2.1
  obtain ⟨d, hd, h4, i, h5⟩ := hH.exists_const hB hc (F := fun x => lst fun t => t ∈ (omega : Q) ∧ y = tvD x t) (fun x hx => (h3 x hx).1) (by prove_def)
  obtain ⟨x, hx⟩ := hB.ne d (hH.mem d hd)
  exact ⟨d, i, hd, Subset.trans h4 h1, h5 x hx ▸ (h3 x (h4 x hx)).1, fun x hx => by rw [← h5 x hx]; exact (h3 x (h4 x hx)).2.symm⟩

variable {U : Type v} [L.Structure U] [IsZF U] (j : EndEmb Q U) {g : U} (hg : ∀ u, u ∈ g ↔ ∃ b, b ∈ H ∧ u = j b)

include hg

/-- The images of the elements of a generic filter satisfy the assumptions of the truth lemma in the larger model. -/
theorem isRGen : IsRGen g where
  nonempty := let ⟨b, hb⟩ := hH.nonempty; ⟨j b, (hg _).2 ⟨b, hb, rfl⟩⟩
  sub b hb x hx := by
    obtain ⟨b, hb', rfl⟩ := (hg _).1 hb
    obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
    exact j.mem_Rl_iff.2 (hB.sub b (hH.mem b hb') x hx')
  ne b hb := by
    obtain ⟨b, hb', rfl⟩ := (hg _).1 hb
    obtain ⟨x, hx⟩ := hB.ne b (hH.mem b hb')
    exact ⟨j x, j.mem_iff.2 hx⟩
  dir b c hb hc := by
    obtain ⟨b, hb', rfl⟩ := (hg _).1 hb
    obtain ⟨c, hc', rfl⟩ := (hg _).1 hc
    obtain ⟨d, hd, h1, h2⟩ := hH.dir b c hb' hc'
    exact ⟨j d, (hg _).2 ⟨d, hd, rfl⟩, j.subset_iff.2 h1, j.subset_iff.2 h2⟩
  dig k hk := by
    obtain ⟨k, hk', rfl⟩ := j.exists_omega hk
    obtain ⟨b, hb⟩ := hH.nonempty
    obtain ⟨c, hc, -, m, h1⟩ := hH.exists_const hB hb (F := fun x => app x k) fun x hx => (mem_Rl.1 (hB.sub b (hH.mem b hb) x hx)).app_mem hk'
    refine ⟨j c, j m, (hg _).2 ⟨c, hc, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
    rw [← j.map_app, h1 x hx']
  dcd m i k hm hi hk := by
    obtain ⟨m, hm', rfl⟩ := j.exists_omega hm
    obtain ⟨i, hi', rfl⟩ := j.exists_omega hi
    obtain ⟨k, hk', rfl⟩ := j.exists_omega hk
    obtain ⟨b, hb⟩ := hH.nonempty
    obtain ⟨c, hc, hcb, l, h1⟩ := hH.exists_const hB hb (F := fun x => SetModel.dcd (tvD x m) (tvD x i) k) (fun x _ => dcd_mem _ _ _) (by prove_def)
    obtain ⟨x₀, hx₀⟩ := hB.ne c (hH.mem c hc)
    have hl : l ∈ (omega : Q) := h1 x₀ hx₀ ▸ dcd_mem _ _ _
    have hR := hB.sub b (hH.mem b hb)
    obtain ⟨d, hd, hdc, r, h2⟩ := hH.exists_const hB hc (F := fun x => app (tvD x m) (pr k (encn (tvD x i) l)))
      (fun x hx => (mem_Rl.1 (tvD_mem (hR x (hcb x hx)) hm')).app_mem (pr_mem hk' (encn_mem (tvD_mem (hR x (hcb x hx)) hi') hl))) (by prove_def)
    refine ⟨j d, j l, j r, (hg _).2 ⟨d, hd, rfl⟩, fun x hx => ?_⟩
    obtain ⟨x, hx', rfl⟩ := j.mem_map.1 hx
    rw [← j.map_tvD, ← j.map_tvD, ← j.map_dcd, h1 x (hdc x hx'), ← j.map_encn, ← j.map_pr, ← j.map_app, h2 x hx']
    exact ⟨rfl, rfl⟩

/-- Each digit of a real computed from the generic real is decided by an element of the filter. -/
theorem exists_app_tvD_xgen (hi : i ∈ (omega : Q)) (hk : k ∈ (omega : Q)) : ∃ b, b ∈ H ∧ ∀ x, x ∈ b → j (app (tvD x i) k) = app (tvD (xgen g) (j i)) (j k) := by
  obtain ⟨b, hb, h1⟩ := (hH.isRGen hB j hg).tvD_xgen (j.mem_omega_iff.2 hi) (j k) (j.mem_omega_iff.2 hk)
  obtain ⟨b, hb', rfl⟩ := (hg _).1 hb
  exact ⟨b, hb', fun x hx => by rw [j.map_app, j.map_tvD]; exact h1 _ (j.mem_iff.2 hx)⟩

/-- If the reals `tvD x i` are equal to `y` for all members `x` of an element of the filter, then so is the real `tvD (xgen g) i`. -/
theorem tvD_xgen_eq (hb : b ∈ H) (hi : i ∈ (omega : Q)) (hy : y ∈ Rl Q) (h : ∀ x, x ∈ b → tvD x i = y) : tvD (xgen g) (j i) = j y := by
  refine Rl_ext (tvD_mem (hH.isRGen hB j hg).xgen_mem (j.mem_omega_iff.2 hi)) (j.mem_Rl_iff.2 hy) fun k hk => ?_
  obtain ⟨k, hk', rfl⟩ := j.exists_omega hk
  obtain ⟨c, hc, h1⟩ := hH.exists_app_tvD_xgen hB j hg hi hk'
  obtain ⟨d, hd, h2, h3⟩ := hH.dir b c hb hc
  obtain ⟨x, hx⟩ := hB.ne d (hH.mem d hd)
  rw [← h1 x (h3 x hx), h x (h2 x hx), j.map_app]

/-- **Every real of the model is computed from the generic real.** -/
theorem exists_tvD_xgen_eq (hy : y ∈ Rl Q) : ∃ i, i ∈ (omega : Q) ∧ tvD (xgen g) (j i) = j y := by
  obtain ⟨b, hb⟩ := hH.nonempty
  obtain ⟨c, i, hc, -, hi, h⟩ := hH.exists_tvD_eq hB hb hy
  exact ⟨i, hi, hH.tvD_xgen_eq hB j hg hc hi hy h⟩

/-- **If a real computed from the generic real belongs to the model, then an element of the filter decides it.** -/
theorem exists_forall_tvD_eq (hi : i ∈ (omega : Q)) (hy : y ∈ Rl Q) (h : tvD (xgen g) (j i) = j y) : ∃ b, b ∈ H ∧ ∀ x, x ∈ b → tvD x i = y := by
  obtain ⟨b, hb⟩ := hH.nonempty
  obtain ⟨c, hc, hcb, h1 | h1⟩ := hH.dich hB hb (P := fun x => tvD x i = y)
  · exact ⟨c, hc, h1⟩
  · have h2 : ∀ x, x ∈ c → (lst fun k => k ∈ (omega : Q) ∧ app (tvD x i) k ≠ app y k) ∈ (omega : Q) ∧
        app (tvD x i) (lst fun k => k ∈ (omega : Q) ∧ app (tvD x i) k ≠ app y k) ≠ app y (lst fun k => k ∈ (omega : Q) ∧ app (tvD x i) k ≠ app y k) := fun x hx => by
      have h3 : ∃ k, k ∈ (omega : Q) ∧ app (tvD x i) k ≠ app y k := by
        by_contra h3
        push Not at h3
        exact h1 x hx (Rl_ext (tvD_mem (hB.sub b (hH.mem b hb) x (hcb x hx)) hi) hy h3)
      obtain ⟨k, hk, h3⟩ := h3
      exact (lst_spec (P := fun k => k ∈ (omega : Q) ∧ app (tvD x i) k ≠ app y k) (isOrd_of_mem_omega hk) ⟨hk, h3⟩ (by prove_def)).2.1
    obtain ⟨d, hd, hdc, k, h3⟩ := hH.exists_const hB hc (F := fun x => lst fun k => k ∈ (omega : Q) ∧ app (tvD x i) k ≠ app y k) (fun x hx => (h2 x hx).1) (by prove_def)
    obtain ⟨x₀, hx₀⟩ := hB.ne d (hH.mem d hd)
    obtain ⟨a, ha, h4⟩ := hH.exists_app_tvD_xgen hB j hg hi (h3 x₀ hx₀ ▸ (h2 x₀ (hdc x₀ hx₀)).1)
    obtain ⟨a', ha', h5, h6⟩ := hH.dir a d ha hd
    obtain ⟨x, hx⟩ := hB.ne a' (hH.mem a' ha')
    have h7 := (h2 x (hdc x (h6 x hx))).2
    rw [h3 x (h6 x hx)] at h7
    have h8 := h4 x (h5 x hx)
    rw [h, ← j.map_app, j.eq_iff] at h8
    exact (h7 h8).elim

end IsFamGen

end FamGen

end SetModel
