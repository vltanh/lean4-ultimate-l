module

public import UltimateL.Basic.Determinacy.Types
public import UltimateL.Basic.Forcing.SmallForcing

/-!
# Elastic sets

Let `D` be a level of a model that is closed under sequences of length `ω`, such as `V_δ` for a Woodin cardinal `δ`.

* `GL M K`: `K` is a level of `M` that is closed under sequences of length `ω`.
* `Elastic D K Q a`: the type of `a` in `Q` over `K` can be stretched, by extenders in `D` with the critical level `K`, to the types of `a` in `Q` over the
  larger levels of `D`.
* `WD M D`: there are arbitrarily large elastic sets, for all levels `Q` and all `a ∈ Q`. This holds for `D = V_δ` in `V_θ` when `δ` is a Woodin cardinal
  (`HasStrongEmb.wd`), and elementary maps with cofinal range preserve it (`WD.map`).

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Lemma 3.22.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### Levels that are closed under sequences of length `ω` -/

/-- `K` is a level of `M` that is closed under sequences of length `ω`. -/
def GL (M K : V) : Prop := IsLvl M K ∧ OmCl K

@[defn] protected theorem DP.gl {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => GL (f c) (g c) := by unfold SetModel.GL; prove_def

/-- The definition of `GL` by a bounded formula. -/
def GlW (o W M K : V) : Prop := LvD o W M K ∧ ∀ s, s ∈ M → IsFunc s o K → s ∈ K

theorem D0.glW {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => GlW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) :=
  .and (.lvD h₀ h₁ h₂ h₃) (.ball h₂ (.imp (.isFunc ⟨_, fun _ _ => rfl⟩ h₀.init h₃.init) (.mem ⟨_, fun _ _ => rfl⟩ h₃.init)))

theorem GL.glW {M K : V} (h : GL M K) : GlW omega (Vs omega) M K := ⟨h.1, fun s _ hs => h.2 s hs⟩

theorem glW_iff {M K : V} (hM : IsTrans M) (hM' : OmCl M) : GlW omega (Vs omega) M K ↔ GL M K :=
  ⟨fun h => ⟨h.1, fun s hs => h.2 s (hM' s (hs.isFn.isFunc fun _ hi => hM _ (show IsLvl M K from h.1).mem _ (hs.app_mem hi))) hs⟩, GL.glW⟩

theorem GL.iff_of_mem {M D K : V} (hM : IsTrans M) (hD : IsLvl M D) (hK : K ∈ D) : GL M K ↔ GL D K := and_congr_left fun _ => IsLvl.iff_of_mem hM hD hK

namespace PEmb

variable {j M N : V} (h : PEmb j M M N)

include h

theorem mem_iff {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j x ∈ app j y ↔ x ∈ y :=
  h.d0 (p := fun _ c => c 0 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))

theorem eq_iff {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j x = app j y ↔ x = y :=
  h.d0 (p := fun _ c => c 0 = c 1) (.eq ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))

theorem subset_iff {x y : V} (hx : x ∈ M) (hy : y ∈ M) : app j x ⊆ app j y ↔ x ⊆ y :=
  h.d0 (p := fun _ c => ∀ z, z ∈ c 0 → z ∈ c 1) (.subset ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))

theorem map_opair (hM : IsMdl M) {x y : V} (hx : x ∈ M) (hy : y ∈ M) : opair x y ∈ M ∧ app j (opair x y) = opair (app j x) (app j y) := by
  obtain ⟨Q, hQ, h1, h2⟩ := hM.exists_lvl ![y] (forall_vecCons hy forall_vecEmpty) x hx
  have h3 : opair x y ∈ M := hM.trans _ hQ.mem _ (hQ.opair_mem h1 (h2 0))
  exact ⟨h3, (h.d0 (p := fun _ c => c 0 = opair (c 1) (c 2)) (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![opair x y, x, y])
    (forall_vecCons h3 (forall_vecCons hx (forall_vecCons hy forall_vecEmpty)))).2 rfl⟩

theorem map_app' (hM : IsMdl M) {f x : V} (hf : f ∈ M) (hx : x ∈ M) : app j (app f x) = app (app j f) (app j x) :=
  (h.d0 (p := fun _ c => c 2 = app (c 0) (c 1)) (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![f, x, app f x])
    (forall_vecCons hf (forall_vecCons hx (forall_vecCons (hM.app_mem hf hx) forall_vecEmpty)))).2 rfl

theorem map_empty (h0 : ∅ ∈ M) : app j ∅ = ∅ :=
  eq_empty_iff.2 ((h.d0 (p := fun _ c => ∀ x, x ∉ c 0) (.isEmpty ⟨_, fun _ _ => rfl⟩) (c := ![∅]) (forall_vecCons h0 forall_vecEmpty)).2 notMem_empty)

theorem map_GL (hM : IsMdl M) (hN : IsMdl N) {K : V} (hK : GL M K) : GL N (app j K) := by
  obtain ⟨L, hL, hL', h1⟩ := h.exists_lvl (c := ![K]) (forall_vecCons hK.1.mem forall_vecEmpty)
  have h2 := (h.d0 (p := fun _ c => GlW (c 0) (c 1) (c 2) (c 3)) (.glW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (c := ![omega, Vs omega, L, K]) (forall_vecCons h.dom.nat (forall_vecCons h.dom.codes (forall_vecCons hL (forall_vecCons hK.1.mem forall_vecEmpty))))).2
    ((GL.iff_of_mem hM.trans hL' (h1 0)).1 hK).glW
  change GlW (app j omega) (app j (Vs omega)) (app j L) (app j K) at h2
  rw [h.nat, h.codes] at h2
  have hjL := h.lvl L hL hL'
  have h3 := (h.mem_iff hK.1.mem hL).2 (h1 0)
  refine ⟨h.lvl K hK.1.mem hK.1, fun s hs => h2.2 s ?_ hs⟩
  refine hjL.full _ (hjL.prod_mem hjL.nat h3) s (hN.omCl s (hs.isFn.isFunc fun i hi => hN.trans _ (h.func.app_mem hK.1.mem) _ (hs.app_mem hi))) fun p hp => hs.1 p hp

end PEmb

/-! ### Elastic sets -/

/-- `P` is the set of the subsets of `K` that belong to `D`. -/
def PowW (K D P : V) : Prop := (∀ X, X ∈ P → X ∈ D ∧ ∀ y, y ∈ X → y ∈ K) ∧ ∀ X, X ∈ D → (∀ y, y ∈ X → y ∈ K) → X ∈ P

theorem powW_iff {K D P : V} : PowW K D P ↔ P = power K ∩ D := by
  constructor
  · rintro ⟨h1, h2⟩
    refine SetModel.ext fun X => ?_
    rw [mem_inter, mem_power]
    exact ⟨fun h => ⟨(h1 X h).2, (h1 X h).1⟩, fun h => h2 X h.2 h.1⟩
  · rintro rfl
    exact ⟨fun X h => ⟨(mem_inter.1 h).2, mem_power.1 (mem_inter.1 h).1⟩, fun X h h' => mem_inter.2 ⟨mem_power.2 h', h⟩⟩

/-- `E` stretches the type of `a` in `Q` over `K` to the type over `C`. -/
def StrE (D W E K C Q a : V) : Prop := IsExtender W E (power K ∩ D) K C ∧ app E (Tp K Q a) = Tp C Q a

@[defn] protected theorem DP.strE {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) :
    DP fun c => StrE (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) := by unfold SetModel.StrE; prove_def

/-- The type of `a` in `Q` over `K` can be stretched to the types over the larger levels of `D`. -/
def Elastic (D K Q a : V) : Prop := K ∈ D ∧ GL D K ∧ ∀ C, C ∈ D → GL D C → K ∈ C → ∀ W, W ∈ D → IsLvl D W → C ∈ W → ∃ E, E ∈ W ∧ StrE D W E K C Q a

@[defn] protected theorem DP.elastic {f₁ f₂ f₃ f₄ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) :
    DP fun c => Elastic (f₁ c) (f₂ c) (f₃ c) (f₄ c) := by unfold SetModel.Elastic; prove_def

/-- The bounded form of `StrE`, when `Q` is a level of `L`. -/
def StrW (o W₀ D L W E K C Q a : V) : Prop := (∃ P, P ∈ D ∧ PowW K D P ∧ ∃ z, z ∈ o ∧ ∃ e, e ∈ o ∧ (∀ x, x ∉ z) ∧ e = succ z ∧ ExtD W o z e E P K C) ∧
  ∃ x, x ∈ D ∧ ∃ y, y ∈ D ∧ TpW o W₀ L K Q a x ∧ TpW o W₀ L C Q a y ∧ y = app E x

/-- The bounded form of `Elastic`, when `Q` is a level of `L`. -/
def ElW (o W₀ D L K Q a : V) : Prop := K ∈ D ∧ GlW o W₀ D K ∧ ∀ C, C ∈ D → GlW o W₀ D C → K ∈ C → ∀ W, W ∈ D → LvD o W₀ D W → C ∈ W →
  ∃ E, E ∈ W ∧ StrW o W₀ D L W E K C Q a

/-- The type of an element of a level belongs to the model. -/
theorem Tp_mem {M K Q a : V} (hM : IsMdl M) (hQ : IsLvl M Q) (hK : K ⊆ Q) (hKM : K ∈ M) (ha : a ∈ Q) : Tp K Q a ∈ M := by
  have h1 := hM.trans _ hQ.mem
  have h2 := hM.sep_mem (P := fun _ c => TpM (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) (.tpM ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
    ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![omega, Vs omega, FinSeq Q, SatF Q, a]) (forall_vecCons (h1 _ hQ.nat) (forall_vecCons (h1 _ hQ.codes)
      (forall_vecCons hQ.finSeq (forall_vecCons hQ.sat (forall_vecCons (h1 _ ha) forall_vecEmpty))))) hKM
  change sep K (fun z => TpM omega (Vs omega) (FinSeq Q) (SatF Q) a z) ∈ M at h2
  convert h2 using 1
  refine SetModel.ext fun z => ?_
  rw [Tp, mem_sep, mem_sep (P := fun z => TpM omega (Vs omega) (FinSeq Q) (SatF Q) a z) (by unfold SetModel.TpM SnocW; prove_def)]
  exact and_congr_right fun hz => (tpM_iff (hK _ hz) hQ.trans ha).symm

section

variable {M D L K Q a : V} (hM : IsMdl M) (hD : GL M D) (hL : IsLvl M L) (hQ : IsLvl M Q) (hQL : Q ∈ L) (hDQ : D ∈ Q) (ha : a ∈ Q)

include hM hD hL hQ hQL hDQ ha

theorem strW_iff {W E C : V} (hK : K ∈ D) (hC : C ∈ D) : StrW omega (Vs omega) D L W E K C Q a ↔ StrE D W E K C Q a := by
  have hQ' := (IsLvl.iff_of_mem hM.trans hL hQL).1 hQ
  have hDM := hM.trans _ hD.1.mem
  have hsub : ∀ {K}, K ∈ D → K ⊆ Q := fun hK z hz => hQ.trans _ hDQ _ (hD.1.trans _ hK _ hz)
  have hTp : ∀ {K}, K ∈ D → Tp K Q a ∈ D := fun hK => hD.1.full _ hK _ (Tp_mem hM hQ (hsub hK) (hDM _ hK) ha) (Tp_subset _ _ _)
  have h0 := empty_mem_omega (V := V)
  constructor
  · rintro ⟨⟨P, -, h1, z, -, e, -, h2, rfl, h3⟩, x, -, y, -, h4, h5, h6⟩
    obtain rfl := powW_iff.1 h1
    obtain rfl := eq_empty_iff.2 h2
    obtain rfl := (tpW_iff hQ' (hsub hK) ha).1 h4
    obtain rfl := (tpW_iff hQ' (hsub hC) ha).1 h5
    exact ⟨h3, h6.symm⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, hD.1.pow _ hK, powW_iff.2 rfl, _, h0, _, succ_mem_omega h0, notMem_empty, rfl, h1⟩, _, hTp hK, _, hTp hC, (tpW_iff hQ' (hsub hK) ha).2 rfl,
      (tpW_iff hQ' (hsub hC) ha).2 rfl, h2.symm⟩

theorem elW_iff : ElW omega (Vs omega) D L K Q a ↔ Elastic D K Q a := by
  have h1 : ∀ {K}, GlW omega (Vs omega) D K ↔ GL D K := glW_iff hD.1.trans hD.2
  refine and_congr_right fun hK => and_congr h1 (forall_congr' fun C => imp_congr_right fun hC => imp_congr h1 (imp_congr_right fun _ => forall_congr' fun W =>
    imp_congr_right fun _ => imp_congr_right fun _ => imp_congr_right fun _ => exists_congr fun E => and_congr_right fun _ => ?_))
  exact strW_iff hM hD hL hQ hQL hDQ ha hK hC

end

namespace D0

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅)
  (h₆ : Vr f₆) (h₇ : Vr f₇) (h₈ : Vr f₈) (h₉ : Vr f₉)

include h₀ h₁ h₂ in
theorem powW : D0 fun A c => PowW (f₀ A c) (f₁ A c) (f₂ A c) :=
  .and (.ball h₂ (.and (.mem ⟨_, fun _ _ => rfl⟩ h₁.init) (.subset ⟨_, fun _ _ => rfl⟩ h₀.init))) (.ball h₁ (.imp (.subset ⟨_, fun _ _ => rfl⟩ h₀.init) (.mem ⟨_, fun _ _ => rfl⟩ h₂.init)))

include h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ in
theorem strW : D0 fun A c => StrW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) (f₇ A c) (f₈ A c) (f₉ A c) := by
  unfold SetModel.StrW
  exact .and (.bex h₂ (.and (.powW h₆.init h₂.init ⟨_, fun _ _ => rfl⟩) (.bex h₀.init (.bex h₀.init.init (.and (.isEmpty ⟨_, fun _ _ => rfl⟩) (.and
      (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.extD h₄.init.init.init h₀.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₅.init.init.init
        ⟨_, fun _ _ => rfl⟩ h₆.init.init.init h₇.init.init.init)))))))
    (.bex h₂ (.bex h₂.init (.and (.tpW h₀.init.init h₁.init.init h₃.init.init h₆.init.init h₈.init.init h₉.init.init ⟨_, fun _ _ => rfl⟩)
      (.and (.tpW h₀.init.init h₁.init.init h₃.init.init h₇.init.init h₈.init.init h₉.init.init ⟨_, fun _ _ => rfl⟩)
        (.eqApp h₅.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))

include h₀ h₁ h₂ h₃ h₄ h₅ h₆ in
theorem elW : D0 fun A c => ElW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold SetModel.ElW
  exact .and (.mem h₄ h₂) (.and (.glW h₀ h₁ h₂ h₄) (.ball h₂ (.imp (.glW h₀.init h₁.init h₂.init ⟨_, fun _ _ => rfl⟩) (.imp (.mem h₄.init ⟨_, fun _ _ => rfl⟩)
    (.ball h₂.init (.imp (.lvD h₀.init.init h₁.init.init h₂.init.init ⟨_, fun _ _ => rfl⟩) (.imp (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.bex ⟨_, fun _ _ => rfl⟩ (.strW h₀.init.init.init h₁.init.init.init h₂.init.init.init h₃.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₄.init.init.init
        ⟨_, fun _ _ => rfl⟩ h₅.init.init.init h₆.init.init.init)))))))))

end D0

/-! ### Many elastic sets -/

/-- For all levels `Q` of `M` that contain `D`, and all `a ∈ Q`, there are arbitrarily large elastic sets in `D`. -/
def WD (M D : V) : Prop := GL M D ∧ ∀ Q, IsLvl M Q → D ∈ Q → ∀ a, a ∈ Q → ∀ K₀, K₀ ∈ D → ∃ K, K₀ ∈ K ∧ Elastic D K Q a

/-- The bounded form of `WD`, for the levels that belong to `L`. -/
def WdW (o W₀ L D : V) : Prop := ∀ Q, Q ∈ L → LvD o W₀ L Q → D ∈ Q → ∀ a, a ∈ Q → ∀ K₀, K₀ ∈ D → ∃ K, K ∈ D ∧ K₀ ∈ K ∧ ElW o W₀ D L K Q a

theorem D0.wdW {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => WdW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  unfold SetModel.WdW
  exact .ball h₂ (.imp (.lvD h₀.init h₁.init h₂.init ⟨_, fun _ _ => rfl⟩) (.imp (.mem h₃.init ⟨_, fun _ _ => rfl⟩) (.ball ⟨_, fun _ _ => rfl⟩ (.ball h₃.init.init
    (.bex h₃.init.init.init (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.elW h₀.init.init.init.init h₁.init.init.init.init h₃.init.init.init.init
      h₂.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))

/-- Every element of `N` belongs to the image of a level of `M`. -/
def Cofin (j M N : V) : Prop := ∀ y, y ∈ N → ∃ Q, IsLvl M Q ∧ y ∈ app j Q

@[defn] protected theorem DP.cofin {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => Cofin (f c) (g c) (h c) := by
  unfold SetModel.Cofin; prove_def

/-- Many elastic sets are preserved by elementary maps with cofinal range. -/
theorem WD.map {j M N D : V} (h : WD M D) (hj : PEmb j M M N) (hc : Cofin j M N) (hM : IsMdl M) (hN : IsMdl N) : WD N (app j D) := by
  have hD' := hj.map_GL hM hN h.1
  refine ⟨hD', fun Q hQ hDQ a ha K₀ hK₀ => ?_⟩
  obtain ⟨L₁, hL₁, h1⟩ := hc Q hQ.mem
  obtain ⟨L, hL, hL', h2⟩ := hj.exists_lvl (c := ![L₁, D]) (forall_vecCons hL₁.mem (forall_vecCons h.1.1.mem forall_vecEmpty))
  have hjL := hj.lvl L hL hL'
  have hQL : Q ∈ app j L := hjL.trans _ ((hj.mem_iff hL₁.mem hL).2 (h2 0)) _ h1
  have h3 := (hj.d0 (p := fun _ c => WdW (c 0) (c 1) (c 2) (c 3)) (.wdW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (c := ![omega, Vs omega, L, D]) (forall_vecCons hj.dom.nat (forall_vecCons hj.dom.codes (forall_vecCons hL (forall_vecCons h.1.1.mem forall_vecEmpty))))).2
    fun X hX hX' hDX b hb K₁ hK₁ => by
      have hXM := (IsLvl.iff_of_mem hM.trans hL' hX).2 hX'
      obtain ⟨K, hK, hK'⟩ := h.2 X hXM hDX b hb K₁ hK₁
      exact ⟨K, hK'.1, hK, (elW_iff hM h.1 hL' hXM hX hDX hb).2 hK'⟩
  change WdW (app j omega) (app j (Vs omega)) (app j L) (app j D) at h3
  rw [hj.nat, hj.codes] at h3
  obtain ⟨K, -, h4, h5⟩ := h3 Q hQL ((IsLvl.iff_of_mem hN.trans hjL hQL).1 hQ) hDQ a ha K₀ hK₀
  exact ⟨K, h4, (elW_iff hN hD' hjL hQ hQL hDQ ha).1 h5⟩

/-! ### Woodin cardinals -/

/-- The levels of `V_θ` are the sets `V_η` for limit ordinals `η`. -/
theorem IsLvl.eq_Vs {θ Q : V} (hθ : IsLim θ) (h : IsLvl (Vs θ) Q) : IsLim (rk Q) ∧ omega ∈ rk Q ∧ rk Q ∈ θ ∧ Q = Vs (rk Q) := by
  have hO := isOrd_rk Q
  have hr := (SetModel.mem_Vs hθ.1).1 h.mem
  have h1 : Q = Vs (rk Q) := by
    refine (h.eq_inter (isTrans_Vs hθ.1)).trans (SetModel.ext fun x => ?_)
    rw [mem_inter]
    exact ⟨fun h => h.1, fun h1 => ⟨h1, Vs_mono hO hθ.1 (hθ.1.1 _ hr) _ h1⟩⟩
  have h2 : omega ∈ rk Q := by have := SetModel.rk_mem h.nat; rwa [rk_ord isOrd_omega] at this
  refine ⟨⟨hO, ⟨_, h2⟩, fun β hβ => ?_⟩, h2, hr, h1⟩
  have hβO := hO.mem hβ
  have hβQ : β ∈ Q := by rw [h1, SetModel.mem_Vs hO, rk_ord hβO]; exact hβ
  have h3 := SetModel.rk_mem (h.union_mem hβQ (h.pair _ hβQ _ hβQ))
  rwa [show β ∪ upair β β = succ β from rfl, rk_ord hβO.succ] at h3

/-- `V_κ` is closed under sequences of length `ω` for an uncountable regular cardinal `κ`. -/
theorem IsReg.omCl_Vs {κ : V} (hκ : IsReg κ) (hω : omega ∈ κ) : OmCl (Vs κ) := fun s hs => by
  have hl := hκ.1
  obtain ⟨β, hβ, h1⟩ := hκ.2 omega hω (lam omega fun i => rk (app s i)) ((isFn_lam _).isFunc fun i hi => by
    rw [app_lam hi]; exact (SetModel.mem_Vs hl.1).1 (hs.app_mem hi))
  refine isTrans_mem_Vs hl (fun p hp => ?_) (prod_mem_Vs hl (ord_mem_Vs hl hω) (Vs_mem_Vs hl hβ))
  obtain ⟨i, x, hi, -, rfl⟩ := mem_prod.1 (hs.1 p hp)
  have h2 := h1 i hi
  rw [app_lam hi] at h2
  rw [(hs.opair_mem_iff hi).1 hp]
  exact mem_prod.2 ⟨i, _, hi, (SetModel.mem_Vs (hl.1.mem hβ)).2 h2, rfl⟩

end ZF

section ZFC

variable [IsZFC V]

/-- **There are many elastic sets below a Woodin cardinal.** -/
theorem HasStrongEmb.wd {δ θ : V} (hδ : HasStrongEmb δ) (hθ : IsLim θ) (hδθ : δ ∈ θ) : WD (Vs θ) (Vs δ) := by
  have hl : IsLim δ := hδ.1.1.1
  have hω : omega ∈ δ := hδ.1.2.1
  have hD : GL (Vs θ) (Vs δ) := ⟨isLvl_Vs hθ hl hω hδθ, hδ.1.1.omCl_Vs hω⟩
  have hTD := isTrans_Vs hl.1
  refine ⟨hD, fun Q hQ hDQ a ha K₀ hK₀ => ?_⟩
  obtain ⟨κ, hκ, hK₀κ, hemb⟩ := hδ.2 (Tp (Vs δ) Q a) (rk K₀) ((SetModel.mem_Vs hl.1).1 hK₀)
  obtain ⟨μ₀, N₀, j₀, h₀⟩ := hemb ∅ (empty_mem_lim hl)
  have hκl := h₀.lim
  have hωκ := h₀.omega_mem
  refine ⟨Vs κ, (SetModel.mem_Vs hκl.1).2 hK₀κ, Vs_mem_Vs hl hκ, ⟨isLvl_Vs hl hκl hωκ hκ, h₀.isReg.omCl_Vs hωκ⟩, fun C _ hC hKC W _ hW hCW => ?_⟩
  obtain ⟨hll, -, hlδ, hCe⟩ := hC.1.eq_Vs hl
  obtain ⟨hwl, -, -, hWe⟩ := hW.eq_Vs hl
  generalize rk C = l at hll hlδ hCe
  generalize rk W = w at hwl hWe
  subst hCe hWe
  obtain ⟨μ, N, j, h⟩ := hemb l hlδ
  have hsub : ∀ {K}, K ∈ Vs δ → Tp (Vs δ) Q a ∩ K = Tp K Q a := fun hK => Tp_inter (hTD _ hK)
  have hP : power (Vs κ) ∩ Vs δ = power (Vs κ) := SetModel.ext fun X => by
    rw [mem_inter]; exact and_iff_left_of_imp fun hX => isTrans_mem_Vs hl (mem_power.1 hX) (Vs_mem_Vs hl hκ)
  have hpC := power_mem_Vs hwl hCW
  have hκC : Vs κ ⊆ Vs l := isTrans_Vs hll.1 _ hKC
  refine ⟨extOf j κ l, isTrans_mem_Vs hwl (fun p hp => ?_) (prod_mem_Vs hwl hpC hpC), ?_, ?_⟩
  · obtain ⟨X, hX, rfl⟩ := (mem_lam).1 hp
    exact opair_mem_prod.2 ⟨mem_power.2 fun z hz => hκC _ (mem_power.1 hX z hz), mem_power.2 fun z hz => (mem_inter.1 hz).2⟩
  · rw [hP]; exact h.isExtender hll hC.2 hpC
  · have h1 := h.agree
    rw [hsub (Vs_mem_Vs hl hκ), hsub (Vs_mem_Vs hl hlδ)] at h1
    rw [extOf, app_lam (mem_power.2 (Tp_subset _ _ _)), h1]

end ZFC

end SetModel
