module

public import UltimateL.Basic.Determinacy.Elastic

/-!
# Ultrapowers that stretch types

* `AgP M N G`: the models `M` and `N` have the same subsets of `G`.
* `Str O M D W E K C N v`: `N` is the ultrapower of the model `O` by an extender `E` that belongs to a model `M`, where `O` and `M` agree on `K`.
  Its embedding is `ultEmb O K v`.
* `Str.tp`: **the one-step lemma of Martin and Steel**. If `a` has in the level `Q` of `O` the type over `K` that `b` has in the level `R` of `M`, and `E` stretches
  the type of `b`, then the image of `a` has in the image of `Q` the type over `C` that `b` has in `R`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Lemma 3.23.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-! ### Models with the same subsets of a set -/

/-- `M` and `N` contain `G` and have the same subsets of `G`. -/
def AgP (M N G : V) : Prop := G ∈ M ∧ G ∈ N ∧ ∀ y, y ⊆ G → (y ∈ M ↔ y ∈ N)

@[defn] protected theorem DP.agP {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DP fun c => AgP (f c) (g c) (h c) := by
  unfold SetModel.AgP; prove_def

namespace AgP

variable {M N N' G G' : V}

theorem refl (h : G ∈ M) : AgP M M G := ⟨h, h, fun _ _ => Iff.rfl⟩

theorem symm (h : AgP M N G) : AgP N M G := ⟨h.2.1, h.1, fun y hy => (h.2.2 y hy).symm⟩

theorem trans (h : AgP M N G) (h' : AgP N N' G) : AgP M N' G := ⟨h.1, h'.2.1, fun y hy => (h.2.2 y hy).trans (h'.2.2 y hy)⟩

theorem mono (hM : IsTrans M) (hN : IsTrans N) (hG : IsTrans G) (h : AgP M N G) (hG' : G' ∈ G) : AgP M N G' :=
  ⟨hM _ h.1 _ hG', hN _ h.2.1 _ hG', fun y hy => h.2.2 y fun z hz => hG _ hG' _ (hy z hz)⟩

/-- Levels that belong to `G` are levels of both models. -/
theorem isLvl_iff [IsZF V] (hM : IsTrans M) (hN : IsTrans N) (h : AgP M N G) (hG : IsLvl M G) (hG' : G' ∈ G) : IsLvl M G' ↔ IsLvl N G' :=
  (IsLvl.iff_of_mem hM hG hG').trans (IsLvl.iff_of_full hG hN (hN _ h.2.1) (fun x hx y hy hyx =>
    hG.full x hx y ((h.2.2 y fun z hz => hG.trans _ hx _ (hyx z hz)).2 hy) hyx) hG').symm

end AgP

section ZF

variable [IsZF V]

theorem IsLvl.app_mem' {M Q u : V} (h : IsLvl M Q) (hu : u ∈ Q) (i : V) : app u i ∈ Q := by
  by_cases hi : i ∈ Q
  · exact h.app_mem hu hi
  · rw [show app u i = ∅ from eq_empty_iff.2 fun z hz => by
      obtain ⟨y, hy, -⟩ := mem_app.1 hz
      exact hi (h.trans _ (h.trans _ (h.trans _ hu _ hy) (upair i i) (by simp [opair])) _ (by simp))]
    exact h.empty_mem

/-! ### The ultrapower by an extender of another model -/

/-- `D` is a level of the model `M`, the extender `E` belongs to the level `W` of `D`, it stretches the subsets of `K` to subsets of `C`, and the model `O` has the same
subsets of `K` as `M`. -/
structure StrCtx (O M D W E K C : V) : Prop where
  mdlO : IsMdl O
  mdlM : IsMdl M
  hD : GL M D
  hK : GL D K
  hC : GL D C
  mem : K ∈ C
  hW : IsLvl D W
  memW : C ∈ W
  ext : IsExtender W E (power K ∩ D) K C
  agree : AgP O M K
  E_mem : E ∈ W

theorem strCtx_iff {O M D W E K C : V} : StrCtx O M D W E K C ↔ IsMdl O ∧ IsMdl M ∧ GL M D ∧ GL D K ∧ GL D C ∧ K ∈ C ∧ IsLvl D W ∧ C ∈ W ∧
    IsExtender W E (power K ∩ D) K C ∧ AgP O M K ∧ E ∈ W :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

@[defn] protected theorem DP.strCtx {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) : DP fun c => StrCtx (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) :=
  (by prove_def : DP fun c => _).congr fun _ => strCtx_iff

namespace StrCtx

variable {O M D W E K C N v : V} (h : StrCtx O M D W E K C)

include h

theorem mem_D {x : V} (hx : x ∈ D) : x ∈ M := h.mdlM.trans _ h.hD.1.mem _ hx

theorem ultCtx : UltCtx O W E (power K ∩ D) K C := by
  have hKW := h.hW.trans _ h.memW _ h.mem
  have hKD := h.hK.1.mem
  have hsub : ∀ {X}, X ⊆ K → X ∈ M → X ∈ D := fun h1 h2 => h.hD.1.full _ hKD _ h2 h1
  have hP : ∀ {X}, X ∈ power K ∩ D → X ⊆ K ∧ X ∈ D := fun h1 => ⟨mem_power.1 (mem_inter.1 h1).1, (mem_inter.1 h1).2⟩
  refine { mdl := h.mdlO, B_mem := h.agree.1, mem_P := fun X => ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_⟩, ext := h.ext, seqW := fun F hF => ?_, funW := fun f hf hf' => ?_
           empty_mem := h.hK.1.empty_mem, transB := h.hK.1.trans, transC := h.hC.1.trans, sub := h.hC.1.trans _ h.mem, omB := h.hK.2, omC := h.hC.2
           appB := fun u hu i => h.hK.1.app_mem' hu i, appC := fun u hu i => h.hC.1.app_mem' hu i, codes := h.hK.1.codes
           fullB := fun u hu y hy hyu => ?_, tcC := h.hC.1.tc }
  · exact ⟨(h.agree.2.2 X (hP h1).1).2 (h.mem_D (hP h1).2), (hP h1).1⟩
  · exact mem_inter.2 ⟨mem_power.2 h2, hsub h2 ((h.agree.2.2 X h2).1 h1)⟩
  · have h1 : F ∈ D := h.hD.2 _ (hF.isFn.isFunc fun i hi => (hP (hF.app_mem hi)).2)
    refine h.hW.full _ (h.hW.prod_mem h.hW.nat (h.hW.pow _ hKW)) _ h1 fun p hp => ?_
    obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hF.1 p hp)
    exact opair_mem_prod.2 ⟨hi, mem_inter.2 ⟨mem_power.2 (hP hx).1, h.hW.full _ hKW _ (hP hx).2 (hP hx).1⟩⟩
  · have h1 : f ⊆ K := fun p hp => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hf'.1 p hp)
      exact h.hK.1.opair_mem ha hb
    exact h.hW.full _ hKW _ (hsub h1 ((h.agree.2.2 f h1).1 hf)) h1
  · have h1 : y ⊆ K := fun z hz => h.hK.1.trans _ hu _ (hyu z hz)
    exact h.hK.1.full _ hu _ (hsub h1 ((h.agree.2.2 y h1).1 hy)) hyu

end StrCtx

/-- Elastic types give extenders. -/
theorem Elastic.strCtx {O M D K Q a C W : V} (h : Elastic D K Q a) (hO : IsMdl O) (hM : IsMdl M) (hD : GL M D) (hC : GL D C) (hK : K ∈ C) (hW : IsLvl D W) (hCW : C ∈ W)
    (hag : AgP O M K) : ∃ E, StrCtx O M D W E K C ∧ app E (Tp K Q a) = Tp C Q a := by
  obtain ⟨E, hE, h1, h2⟩ := h.2.2 C hC.1.mem hC hK W hW.mem hW hCW
  exact ⟨E, ⟨hO, hM, hD, h.2.1, hC, hK, hW, hCW, h1, hag, hE⟩, h2⟩

end ZF

section ZFC

variable [IsZFC V]

namespace StrCtx

variable {O M D W E K C N v : V} (h : StrCtx O M D W E K C)

include h

theorem exists_isUlt : ∃ N v, IsUlt E (power K ∩ D) K C O N v := h.ultCtx.exists_isUlt

end StrCtx

namespace StrCtx

variable {O M D W E K C N v : V} (h : StrCtx O M D W E K C)

include h

section

variable (hU : IsUlt E (power K ∩ D) K C O N v)

include hU

theorem isMdl : IsMdl N := h.ultCtx.isMdl hU

theorem pEmb : PEmb (ultEmb O K v) O O N := h.ultCtx.pEmb hU

theorem cofin : Cofin (ultEmb O K v) O N := fun y hy => by
  obtain ⟨Q, hQ, -, h1⟩ := h.ultCtx.exists_lvl_iu hU hy h.agree.1
  exact ⟨Q, hQ, by rwa [app_ultEmb hQ.mem]⟩

/-- The embedding is the identity on `K`. -/
theorem app_eq {x : V} (hx : x ∈ K) : app (ultEmb O K v) x = x := by rw [app_ultEmb (h.ultCtx.mem_M hx), h.ultCtx.iu_eq hU hx]

theorem sub_app : C ⊆ app (ultEmb O K v) K := by rw [app_ultEmb h.agree.1]; exact h.ultCtx.C_sub_iu hU

/-- The model `M` and the ultrapower have the same subsets of the elements of `C`. -/
theorem agP {G : V} (hG : G ∈ C) : AgP M N G := by
  have hGD := h.hD.1.trans _ h.hC.1.mem _ hG
  refine ⟨h.mem_D hGD, h.ultCtx.C_sub hU _ hG, fun y hy => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩
  · exact h.ultCtx.C_sub hU _ (h.hC.1.full _ hG _ (h.hD.1.full _ hGD _ h1 hy) hy)
  · exact h.mem_D (h.hD.1.trans _ h.hC.1.mem _ (h.ultCtx.mem_of_subset hU h1 hG hy))

/-- The model `M` and the ultrapower have the same levels in `C`. -/
theorem isLvl_iff {G : V} (hG : G ∈ C) : IsLvl N G ↔ IsLvl M G := by
  have hGD := h.hD.1.trans _ h.hC.1.mem _ hG
  rw [IsLvl.iff_of_mem h.mdlM.trans h.hD.1 hGD, IsLvl.iff_of_mem h.hD.1.trans h.hC.1 hG]
  exact IsLvl.iff_of_full h.hC.1 hU.trans (h.ultCtx.C_sub hU) (fun x hx y hy hyx => h.ultCtx.mem_of_subset hU hy hx hyx) hG

theorem gl_iff {G : V} (hG : G ∈ C) : GL N G ↔ GL M G := and_congr_left fun _ => h.isLvl_iff hU hG

/-- The image of a set `X` of the extender agrees on `C` with the value of the extender. -/
theorem app_inter {X : V} (hX : X ∈ power K ∩ D) : app (ultEmb O K v) X ∩ C = app E X := by
  rw [app_ultEmb ((h.ultCtx.mem_P _).1 hX).1]
  refine SetModel.ext fun z => ?_
  rw [mem_inter]
  obtain ⟨Y, -, hf, h4⟩ := h.ext.1
  exact ⟨fun ⟨h5, h6⟩ => (h.ultCtx.mem_iu_iff hU h6 hX).1 h5, fun h5 => have h6 := h4 _ (hf.app_mem hX) _ h5; ⟨(h.ultCtx.mem_iu_iff hU h6 hX).2 h5, h6⟩⟩

/-- **The one-step lemma.** If `a'` has in the level `Q'` of `O` the type over `K` that `a` has in `Q`, and `E` stretches this type, then the image of `a'` has in the image
of `Q'` the type over `C` that `a` has in `Q`. -/
theorem tp_eq {Q Q' a a' : V} (hE : app E (Tp K Q a) = Tp C Q a) (hQ' : IsLvl O Q') (hKQ : K ⊆ Q') (ha' : a' ∈ Q') (h1 : Tp K Q' a' = Tp K Q a) :
    Tp C (app (ultEmb O K v) Q') (app (ultEmb O K v) a') = Tp C Q a := by
  have h2 : Tp K Q' a' ∈ O := Tp_mem h.mdlO hQ' hKQ h.agree.1 ha'
  have h3 : Tp K Q' a' ∈ power K ∩ D := (h.ultCtx.mem_P _).2 ⟨h2, Tp_subset _ _ _⟩
  rw [← Tp_inter (h.sub_app hU), ← (h.pEmb hU).map_Tp h.mdlO hU.trans hQ' hKQ h.agree.1 ha' h2, h.app_inter hU h3, h1, hE]

end

end StrCtx

end ZFC

end SetModel
