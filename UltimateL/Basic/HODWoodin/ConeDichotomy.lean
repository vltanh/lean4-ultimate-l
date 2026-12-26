module

public import UltimateL.Basic.HODWoodin.ConeInaccessible
public import UltimateL.Basic.HODWoodin.StrongNormalityCore

/-!
# The dichotomy for the reflection function on a cone

`V` is a model of ZF and AD, and `H_d` is the model of the sets that are hereditarily ordinal definable from `Y` and an element of the `Y`-degree `d`. The cardinal
`Θ_d` is the cardinal successor of the reals of `H_d`. A structure `S_d` on `V_{Θ_d}` in `H_d` and an ordinal `λ_d ∈ Θ_d` give the cardinal `κ_d`, the reflection
function `F_d` and the large subsets of `κ_d`, all in `H_d`. The statements are about families, that is, definable functions on the degrees.

## Main definitions

* `CnDat Y S l`: the sets `S_d`, `λ_d` are such data for a cone, and the base of `S_d` is the degree `d`.
* `CnStrongNormality Y`: strong normality for the reflection functions of families, for a cone.

## Main results

* `AD.cone_cDet`, `AD.cone_real`: determinacy in `H_d` of the games with a uniform payoff, and the uniform choice of a real of `H_d`, in terms of uniform statements.
* `AD.cone_dich`: for a relation in a family, for all reals `y` of `H_d`, the set of the `δ ∈ κ_d` such that the relation holds for `δ` and the ordinal with the code
  `y` below `F_d δ` is large, or its complement is large.
* `AD.cone_dich_set`, `AD.cone_codes`, `AD.cone_codes_set`: the dichotomy for a family of sets, and the determinacy of the coding games for families of functions and
  sets.

## References

* P. Koellner, W. H. Woodin, *Large cardinals from determinacy*, Handbook of Set Theory (2010), Section 5.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Families of data for the reflection function -/

/-- The data of a reflection function: `c 1` is a structure on `V_Θ` for `Θ = c 0`, its base is `c 3`, and `c 2` is an ordinal below `Θ`. -/
def RDat (A : ZModel.{u}) (c : Fin 4 → A) : Prop := Dat (c 0) (c 1) ∧ c 2 ∈ c 0 ∧ prt (c 1) 1 = c 3

section

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The sets `S_d` and `λ_d` are data of a reflection function in `H_d`, for a cone. The cardinal is `Θ_d`, and the base is the degree `d`. -/
def CnDat (Y : V) (S l : V → V) : Prop :=
  Cn (DY Y) fun x => relP (HY Y (dgr Y x)) RDat ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), dgr Y x]

/-- **Strong normality on a cone**, for the reflection functions of definable families `S_d`, `λ_d`: if `g_d` is a definable family of functions from `κ_d` to `κ_d`
in `H_d` with `g_d(δ) ∈ F_d(δ)` on a large set, then for a cone there is a real `y` of `H_d` such that `g_d(δ)` is the ordinal with the code `y` below `F_d(δ)`, on a
large set. -/
def CnStrongNormality (Y : V) : Prop := ∀ S l g : V → V, DT (fun c : Fin 1 → V => S (c 0)) → DT (fun c : Fin 1 → V => l (c 0)) → DT (fun c : Fin 1 → V => g (c 0)) →
  CnDat Y S l →
  Cn (DY Y) (fun x => relP (HY Y (dgr Y x)) (fun _ (c : Fin 4 → _) => IsFunc (c 3) (kp (c 0) (c 1)) (kp (c 0) (c 1)) ∧
    Large (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun d => app (c 3) d ∈ Ff (c 0) (c 1) d)) ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), g (dgr Y x)]) →
  Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun A (c : Fin 4 → _) => ∃ y, y ∈ Rl A ∧ Large (c 0) (c 1) (c 2) (snEq (c 0) (c 1) (c 3) y))
    ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), g (dgr Y x)]

end

/-! ### Values of a real parameter -/

section OneModel

variable {V : Type u} [L.Structure V] [IsZFC V] {Θ S l r y : V}

/-- If the reals `cf r b` for `b` in the base are codes below `l` of the ordinal with the code `y`, then the ordinals with the code `y` below `F d` are given by the
function `ηf` with the parameter `r`, for almost all `d`. -/
theorem ae_pv_eq_snF (D : Dat Θ S) (hl : l ∈ Θ) (hr : r ∈ Rl V) (hy : y ∈ Rl V) (h : ∀ b, b ∈ prt S 1 → pv S l (cf r b) = pv S l y) :
    Ae Θ S l fun d => pv S (Ff Θ S d) y = snF S (mk (num 1) r) (Ff Θ S d) := by
  have h1 : mk (num 1) r ∈ Rl V := mk_mem (num_mem_omega 1) hr
  refine ae_Ff D hl (R := fun a _ => pv S a y = snF S (mk (num 1) r) a) ?_ ?_
  · exact .of_dl (.eq D (.pv D (.var D 0) (.real D hy) fun _ _ h => ⟨h.1, hy⟩) (fn_snF D h1 (.var D 0) fun _ _ h => h.1))
  · by_cases h0 : l = ∅
    · subst h0
      rw [D.zero y hy]
      exact (eq_empty_iff.2 fun z hz => notMem_empty z (snF_subset _ _ _ _ hz)).symm
    · exact (snF_one D (D.card.isOrd.mem hl) hr h (D.maps l hl h0 y hy)).symm

/-- The dichotomy for a set of ordinals `d` that is described with `ηf (F d)`, for a real parameter as in `ae_pv_eq_snF`, gives the dichotomy for the set that is
described with the ordinals with the code `y` below `F d`. -/
theorem Dich.of_snF (D : Dat Θ S) (hl : l ∈ Θ) (hr : r ∈ Rl V) (hy : y ∈ Rl V) (h : ∀ b, b ∈ prt S 1 → pv S l (cf r b) = pv S l y) {P : V → V → Prop}
    (hP : DP fun c : Fin 2 → V => P (c 0) (c 1)) (h' : Dich Θ S l (sep (kp Θ S) fun d => P d (snF S (mk (num 1) r) (Ff Θ S d)))) :
    Dich Θ S l (sep (kp Θ S) fun d => P d (pv S (Ff Θ S d) y)) := by
  have hP' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => P (f c) (g c) := fun hf hg => DP.comp₂ hP hf hg
  refine h'.of_ae D hl ((ae_pv_eq_snF D hl hr hy h).mono fun d hd h1 => ?_)
  have hm : ∀ z, z ∈ sep (kp Θ S) (fun d => P d (snF S (mk (num 1) r) (Ff Θ S d))) ↔ z ∈ kp Θ S ∧ P z (snF S (mk (num 1) r) (Ff Θ S z)) := fun z => mem_sep
  have hm' : ∀ z, z ∈ sep (kp Θ S) (fun d => P d (pv S (Ff Θ S d) y)) ↔ z ∈ kp Θ S ∧ P z (pv S (Ff Θ S z) y) := fun z => mem_sep
  rw [hm, hm', h1]

end OneModel

/-! ### Statements about families in the models of the degrees -/

section Families

variable {V : Type u} [L.Structure V] [IsZF V] {Y : V} {n : ℕ}

omit [IsZF V] in
theorem relP_of {k : ℕ} {N : V → Prop} [IsZF (classSub N)] {Φ : ∀ A : ZModel.{u}, (Fin k → A) → Prop} {c : Fin k → V} (h : relP N Φ c) (h' : ∀ i, N (c i)) :
    Φ ⟨classSub N⟩ fun i => ⟨c i, h' i⟩ := by
  obtain ⟨_, h1⟩ := h
  exact h1

/-- A uniform statement about a family holds in the models `H_d` for a cone, or it fails in them for a cone. -/
theorem AD.cone_dichP (h : AD V) {Φ : ∀ A : ZModel.{u}, (Fin n → A) → Prop} (hΦ : UP Φ) {p : V → Fin n → V} (hp : ∀ i, DT fun c : Fin 1 → V => p (c 0) i) :
    Cn (DY Y) (fun x => relP (HY Y (dgr Y x)) Φ (p (dgr Y x))) ∨ Cn (DY Y) fun x => ¬ relP (HY Y (dgr Y x)) Φ (p (dgr Y x)) :=
  Cn.dich_dgr h (P := fun d => relP (HY Y d) Φ (p d)) (.relP_HY hΦ (.const Y) (.var 0) hp)

/-- The game with a payoff that is given by a uniform term is determined in the models `H_d`, for a cone. -/
theorem AD.cone_cDet (h : AD V) {F : ∀ A : ZModel.{u}, (Fin n → A) → A} (hF : UT F) {p : V → Fin n → V} (hp : ∀ i, DT fun c : Fin 1 → V => p (c 0) i)
    (hH : Cn (DY Y) fun x => ∀ i, HY Y (dgr Y x) (p (dgr Y x) i)) :
    Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun A c => CDet (F A c)) (p (dgr Y x)) := by
  have h1 := h.cone_det (Y := Y) (A := fun d => relT (HY Y d) F (p d)) (hH.mono fun x _ h1 => relT_mem h1) (.relT_HY hF (.const Y) (.var 0) hp)
  refine (hH.and (isDegree_DY Y) h1).mono fun x _ ⟨h2, h3, h4⟩ => ⟨h2, ?_⟩
  have h5 : (⟨relT (HY Y (dgr Y x)) F (p (dgr Y x)), h3 0⟩ : classSub (HY Y (dgr Y x))) = F ⟨classSub (HY Y (dgr Y x))⟩ fun i => ⟨_, h2 i⟩ :=
    Subtype.ext (relT_of h2)
  have h6 : CDet (⟨relT (HY Y (dgr Y x)) F (p (dgr Y x)), h3 0⟩ : classSub (HY Y (dgr Y x))) := h4
  rwa [h5] at h6

omit [IsZF V] in
theorem relP_cons {k : ℕ} {N : V → Prop} [IsZF (classSub N)] {Φ : ∀ A : ZModel.{u}, (Fin (k + 1) → A) → Prop} {c : Fin k → V} {a : V} (h : ∀ i, N (c i)) (ha : N a) :
    relP N Φ (Fin.cons a c) ↔ Φ ⟨classSub N⟩ (Fin.cons ⟨a, ha⟩ fun i => (⟨c i, h i⟩ : classSub N)) := by
  rw [← relP_coe (N := N) (Φ := Φ)]
  have h1 : (Fin.cons a c : Fin (k + 1) → V) = fun i => ((Fin.cons ⟨a, ha⟩ fun i => (⟨c i, h i⟩ : classSub N) : Fin (k + 1) → classSub N) i : V) :=
    funext (Fin.cases rfl fun _ => rfl)
  rw [h1]

/-- If in the models `H_d` some real has a uniform property, for a cone, then there is one real `r` such that in `H_d` the reals `cf r b` for `b ∈ d` have the
property, for a cone. -/
theorem AD.cone_real (h : AD V) {Φ : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop} (hΦ : UP Φ) {p : V → Fin n → V} (hp : ∀ i, DT fun c : Fin 1 → V => p (c 0) i)
    (hH : Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun A c => ∃ a, a ∈ Rl A ∧ Φ A (Fin.cons a c)) (p (dgr Y x))) :
    ∃ r, r ∈ Rl V ∧ Cn (DY Y) fun x => ∃ (hr : HY Y (dgr Y x) r) (h : ∀ i, HY Y (dgr Y x) (p (dgr Y x) i)),
      (⟨r, hr⟩ : classSub (HY Y (dgr Y x))) ∈ Rl (classSub (HY Y (dgr Y x))) ∧
      ∀ b : classSub (HY Y (dgr Y x)), (b : V) ∈ dgr Y x → Φ ⟨classSub (HY Y (dgr Y x))⟩ (Fin.cons (cf ⟨r, hr⟩ b) fun i => (⟨_, h i⟩ : classSub (HY Y (dgr Y x)))) := by
  have hdef : DP fun c : Fin 2 → V => relP (HY Y (c 0)) Φ (Fin.cons (c 1) (p (c 0))) := .relP_HY hΦ (.const Y) (.var 0)
    (Fin.cases (.var 1) fun i => (hp i).subst (t := fun _ => _) fun _ => DT.var 0)
  have hdef' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => relP (HY Y (f c)) Φ (Fin.cons (g c) (p (f c))) := fun hf hg =>
    DP.comp₂ (P := fun d a => relP (HY Y d) Φ (Fin.cons a (p d))) hdef hf hg
  have hm : ∀ {d a}, a ∈ sep (Rl V) (fun a => relP (HY Y d) Φ (Fin.cons a (p d))) ↔ a ∈ Rl V ∧ relP (HY Y d) Φ (Fin.cons a (p d)) := mem_sep (hdef' (.const _) (.var 0))
  have hD := isDegree_DY Y
  obtain ⟨r, hr, -, h1⟩ := h.cone_choice (Y := Y) (A := fun d => sep (Rl V) fun a => relP (HY Y d) Φ (Fin.cons a (p d))) (hH.mono fun x hx ⟨h1, a, ha, h2⟩ => by
    have h3 : (a : V) ∈ Rl V := (HY.emb Y (dgr Y x)).mem_Rl_iff.2 ha
    exact ⟨a, hm.2 ⟨h3, (relP_cons h1 a.2).2 h2⟩, h3, ((mem_Rd_dgr hx).1 (mem_Rd.2 ⟨h3, a.2⟩)).2⟩) (.sep .Rl (hdef' (.var 0) (.var 1)))
  refine ⟨r, hr, (hH.and hD (h1.and hD (cn_cone hr))).mono fun x hx ⟨⟨h2, _⟩, h3, hrx⟩ => ?_⟩
  have hrH : HY Y (dgr Y x) r := (mem_Rd.1 ((mem_Rd_dgr hx).2 ⟨hr, hrx⟩)).2
  refine ⟨hrH, h2, (HY.emb Y (dgr Y x)).mem_Rl_iff (x := ⟨r, hrH⟩) |>.1 hr, fun b hb => ?_⟩
  have h4 := (hm.1 (h3 b hb)).2
  have h5 : cf r b = ((cf ⟨r, hrH⟩ b : classSub (HY Y (dgr Y x))) : V) := ((HY.emb Y (dgr Y x)).map_cf ⟨r, hrH⟩ b).symm
  rw [h5] at h4
  exact (relP_cons h2 _).1 h4

/-! ### The dichotomy -/

/-- **The dichotomy on a cone.** Let `S_d`, `λ_d` be definable data of a reflection function, and let `Ψ` be a uniform relation with a definable parameter `G_d ∈
H_d`. For a cone, the following holds in `H_d`: for each real `y`, the set of the `δ ∈ κ` such that `Ψ` holds for `δ` and the ordinal with the code `y` below `F δ`
is large, or its complement is large. -/
theorem AD.cone_dich (h : AD V) {Ψ : ∀ A : ZModel.{u}, A → A → A → Prop} (hΨ : UP fun A (c : Fin 3 → A) => Ψ A (c 0) (c 1) (c 2)) {S l G : V → V}
    (hS : DT fun c : Fin 1 → V => S (c 0)) (hl : DT fun c : Fin 1 → V => l (c 0)) (hG : DT fun c : Fin 1 → V => G (c 0)) (hD : CnDat Y S l)
    (hG' : Cn (DY Y) fun x => HY Y (dgr Y x) (G (dgr Y x))) :
    Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun A (c : Fin 4 → A) => ∀ y, y ∈ Rl A →
      Dich (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun δ => Ψ A (c 3) δ (pv (c 1) (Ff (c 0) (c 1) δ) y))) ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), G (dgr Y x)] := by
  have hD' := isDegree_DY Y
  have hΨ' : ∀ {n : ℕ} {f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A}, UT f₁ → UT f₂ → UT f₃ → UP fun A c => Ψ A (f₁ A c) (f₂ A c) (f₃ A c) :=
    fun {n f₁ f₂ f₃} h1 h2 h3 => hΨ.subst (t := ![f₁, f₂, f₃]) (Fin.cases h1 (Fin.cases h2 (Fin.cases h3 fun i => i.elim0)))
  have hS' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => S (f c) := fun hf => hS.subst (t := fun _ => _) fun _ => hf
  have hl' : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => l (f c) := fun hf => hl.subst (t := fun _ => _) fun _ => hf
  have hG₁ : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => G (f c) := fun hf => hG.subst (t := fun _ => _) fun _ => hf
  let Φ : ∀ A : ZModel.{u}, (Fin 5 → A) → Prop := fun A c => ∃ y, y ∈ Rl A ∧ pv (c 1) (c 2) y = c 4 ∧
    ¬ Dich (c 0) (c 1) (c 2) (sep (kp (c 0) (c 1)) fun δ => Ψ A (c 3) δ (pv (c 1) (Ff (c 0) (c 1) δ) y))
  have hΦ : UP Φ := by simp only [Φ]; prove_up
  let w : V → V → Fin 5 → V := fun d α => ![ThD Y d, S d, l d, G d, α]
  have hw : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → ∀ i, DT fun c => w (f c) (g c) i := fun hf hg i => by fin_cases i <;> prove_def
  have hQ : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => relP (HY Y (f c)) Φ (w (f c) (g c)) := fun hf hg => .relP_HY hΦ (.const Y) hf (hw hf hg)
  rcases h.least_ord_family (Y := Y) (Q := fun d α => relP (HY Y d) Φ (w d α)) (hQ (.var 0) (.var 1)) with h1 | h1
  · refine ((hD.and hD' hG').and hD' h1).mono fun x hx ⟨⟨⟨h2, h3⟩, h4⟩, h5⟩ => ?_
    have h6 : ∀ i, HY Y (dgr Y x) (![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), G (dgr Y x)] i) := fun i => by fin_cases i <;> [exact h2 0; exact h2 1; exact h2 2; exact h4]
    refine ⟨h6, fun y hy => ?_⟩
    by_contra h7
    have h8 : IsOrd (pv (⟨_, h2 1⟩ : classSub (HY Y (dgr Y x))) ⟨_, h2 2⟩ y) := h3.1.card.isOrd.mem (pv_mem h3.1 h3.2.1 hy)
    refine h5 _ ((HY.emb Y (dgr Y x)).isOrd_iff.2 h8) ⟨fun i => ?_, y, hy, rfl, h7⟩
    fin_cases i <;> [exact h2 0; exact h2 1; exact h2 2; exact h4; exact Subtype.property _]
  · exfalso
    let α : V → V := fun d => lst fun α => relP (HY Y d) Φ (w d α)
    have hα : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => α (f c) := fun hf => by simp only [α]; exact .lst (hQ hf.comp_init (.var _))
    obtain ⟨r, hr, h2⟩ := h.cone_real (Y := Y) (Φ := fun A (c : Fin 6 → A) => pv (c 2) (c 3) (c 0) = c 5) (by prove_up) (p := fun d => w d (α d))
      (hw (.var 0) (hα (.var 0))) (h1.mono fun x hx ⟨_, ⟨h2, y, hy, h3, _⟩, _⟩ => ⟨h2, y, hy, h3⟩)
    have h3 := (hD.and hD' hG').and hD' h2
    have h4 := h.cone_cDet (Y := Y) (F := fun A (c : Fin 5 → A) => gPay (c 0) (c 1) (c 2)
      (sep (kp (c 0) (c 1)) fun δ => Ψ A (c 3) δ (snF (c 1) (mk (num 1) (c 4)) (Ff (c 0) (c 1) δ))))
      (by prove_up) (p := fun d => w d r) (hw (.var 0) (.const r)) (h3.mono fun x hx ⟨⟨⟨h3, _⟩, h4⟩, h5, _⟩ i => by
        fin_cases i <;> [exact h3 0; exact h3 1; exact h3 2; exact h4; exact h5])
    obtain ⟨x, hx, ⟨-, ⟨h12, y, hy, h13, h14⟩, -⟩, ⟨⟨⟨h5, h6⟩, h7⟩, hrH, h8, hrR, h9⟩, h10, h11⟩ := Cn.exists hD' (h1.and hD' (h3.and hD' h4))
    obtain ⟨h15, h16, h17⟩ := h6
    refine h14 (Dich.of_snF h15 h16 hrR hy (fun b hb => (h9 b ?_).trans h13.symm) (P := Ψ ⟨classSub (HY Y (dgr Y x))⟩ ⟨_, h12 3⟩) ?_ (dich_of_cDet h15 h16 h11))
    · rw [h17] at hb; exact SetModel.coe_mem_coe.2 hb
    · exact (hΨ.dp ⟨classSub (HY Y (dgr Y x))⟩).subst (t := ![fun _ => ⟨_, h12 3⟩, fun c => c 0, fun c => c 1])
        (Fin.cases (.const _) (Fin.cases (.var 0) (Fin.cases (.var 1) fun i => i.elim0)))

/-- For a definable family of sets `T_d ∈ H_d` and for a cone, the set `T_d` or its complement in `κ_d` is large in `H_d`. -/
theorem AD.cone_dich_set (h : AD V) {S l T : V → V} (hS : DT fun c : Fin 1 → V => S (c 0)) (hl : DT fun c : Fin 1 → V => l (c 0)) (hT : DT fun c : Fin 1 → V => T (c 0))
    (hD : CnDat Y S l) (hT' : Cn (DY Y) fun x => HY Y (dgr Y x) (T (dgr Y x))) :
    Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun _ (c : Fin 4 → _) => Dich (c 0) (c 1) (c 2) (c 3)) ![ThD Y (dgr Y x), S (dgr Y x), l (dgr Y x), T (dgr Y x)] := by
  have hD' := isDegree_DY Y
  have h1 := hD.and hD' hT'
  have h2 := h.cone_cDet (Y := Y) (F := fun _ (c : Fin 4 → _) => gPay (c 0) (c 1) (c 2) (c 3)) (by prove_up) (p := fun d => ![ThD Y d, S d, l d, T d])
    (fun i => by fin_cases i <;> [exact .ThD (.const Y) (.var 0); exact hS; exact hl; exact hT]) (h1.mono fun x _ ⟨⟨h2, _⟩, h3⟩ i => by
      fin_cases i <;> [exact h2 0; exact h2 1; exact h2 2; exact h3])
  exact (h1.and hD' h2).mono fun x _ ⟨⟨⟨_, h3⟩, _⟩, h4, h5⟩ => ⟨h4, dich_of_cDet h3.1 h3.2.1 h5⟩

/-- **Codes for families of functions.** For a definable family of functions `g_d ∈ H_d` and for a cone, the coding game for `g_d` is determined in `H_d`. So
`fn_of_cDet` applies to `g_d`. -/
theorem AD.cone_codes (h : AD V) {S g : V → V} (hS : DT fun c : Fin 1 → V => S (c 0)) (hg : DT fun c : Fin 1 → V => g (c 0))
    (hS' : Cn (DY Y) fun x => HY Y (dgr Y x) (S (dgr Y x))) (hg' : Cn (DY Y) fun x => HY Y (dgr Y x) (g (dgr Y x))) :
    Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun _ (c : Fin 3 → _) => CDet (qPay (c 0) (c 1) (c 2))) ![ThD Y (dgr Y x), S (dgr Y x), g (dgr Y x)] :=
  h.cone_cDet (Y := Y) (F := fun _ (c : Fin 3 → _) => qPay (c 0) (c 1) (c 2)) (by prove_up) (p := fun d => ![ThD Y d, S d, g d])
    (fun i => by fin_cases i <;> [exact .ThD (.const Y) (.var 0); exact hS; exact hg]) ((hS'.and (isDegree_DY Y) hg').mono fun x _ ⟨h2, h3⟩ i => by
      fin_cases i <;> [exact HY.ThD Y _; exact h2; exact h3])

/-- **Codes for families of sets.** For a definable family of sets `G_d ∈ H_d` and for a cone, the coding game for the characteristic function of `G_d` on `κ_d` is
determined in `H_d`. So `dl_of_cDet` applies to `G_d`. -/
theorem AD.cone_codes_set (h : AD V) {S G : V → V} (hS : DT fun c : Fin 1 → V => S (c 0)) (hG : DT fun c : Fin 1 → V => G (c 0))
    (hS' : Cn (DY Y) fun x => HY Y (dgr Y x) (S (dgr Y x))) (hG' : Cn (DY Y) fun x => HY Y (dgr Y x) (G (dgr Y x))) :
    Cn (DY Y) fun x => relP (HY Y (dgr Y x)) (fun _ (c : Fin 3 → _) => CDet (qPay (c 0) (c 1) (chi (kp (c 0) (c 1)) (c 2)))) ![ThD Y (dgr Y x), S (dgr Y x), G (dgr Y x)] :=
  h.cone_cDet (Y := Y) (F := fun _ (c : Fin 3 → _) => qPay (c 0) (c 1) (chi (kp (c 0) (c 1)) (c 2))) (by prove_up) (p := fun d => ![ThD Y d, S d, G d])
    (fun i => by fin_cases i <;> [exact .ThD (.const Y) (.var 0); exact hS; exact hG]) ((hS'.and (isDegree_DY Y) hG').mono fun x _ ⟨h2, h3⟩ i => by
      fin_cases i <;> [exact HY.ThD Y _; exact h2; exact h3])

end Families

end SetModel
