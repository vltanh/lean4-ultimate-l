module

public import UltimateL.Basic.Determinacy.Construction
public import UltimateL.Basic.Determinacy.SequenceRecursion

/-!
# The rounds of the construction along all finite sequences

* `ItInv`: the properties of the first `n + 1` rounds for a sequence `s` of length `n`. Every round is a sequence with the values `M, j, u, O, e, g, K, K', w, G` and the data
  of its two extenders.
* `MSys.exists_iterations`: the rounds can be chosen for all finite sequences `s` at the same time, such that the rounds for `s ↾ k` are the first rounds for `s`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- The value of a round at the number `i`. -/
local notation:max st "⟪" i "⟫" => app st (num i)

/-- The last round `r'` is obtained from the round `r` before it and the round `q` to which the first extender is applied. -/
def ItStp (D Γ s m r q r' : V) : Prop := Stp₁ D Γ s r⟪0⟫ r⟪1⟫ q⟪3⟫ q⟪4⟫ q⟪5⟫ q⟪6⟫ r⟪9⟫ r'⟪3⟫ r'⟪4⟫ r'⟪5⟫ r'⟪10⟫ r'⟪11⟫ r'⟪12⟫ r'⟪13⟫ r'⟪14⟫ r'⟪15⟫ ∧
  Stp₂ D m r⟪0⟫ r⟪1⟫ r⟪2⟫ r'⟪3⟫ r'⟪4⟫ r'⟪9⟫ r'⟪0⟫ r'⟪1⟫ r'⟪2⟫ r'⟪14⟫ r'⟪15⟫ r'⟪16⟫ r'⟪17⟫ r'⟪18⟫ r'⟪19⟫

@[defn] protected theorem DP.itStp {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) : DP fun c => ItStp (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold SetModel.ItStp; prove_def

/-- The properties of the rounds `h(0), …, h(n)` for a sequence `s` of length `n`. -/
structure ItInv (A B D Γ Z c Y ν l s h : V) : Prop where
  fn : IsFn h (succ (dom s))
  ge : GE A B (app h (dom s))⟪1⟫ (app h (dom s))⟪0⟫
  func : IsFunc (app h (dom s))⟪2⟫ (succ (dom s)) (app (app h (dom s))⟪1⟫ Y)
  recs : ∀ i, i ∈ succ (dom s) → Rec A B D Γ Z c (app h i)⟪3⟫ (app h i)⟪4⟫ (app h i)⟪5⟫ (app h i)⟪6⟫ (app h i)⟪7⟫ (app h i)⟪8⟫ (app h i)⟪9⟫
  rel : ∀ i, i ∈ succ (dom s) → RelM D Γ (app ν (rst s i)) (app h (dom s))⟪0⟫ (app h (dom s))⟪1⟫ (app (app h (dom s))⟪2⟫ i) (app h i)⟪3⟫ (app h i)⟪7⟫ (app h i)⟪8⟫ (app h i)⟪9⟫
  mono : ∀ i, i ∈ succ (dom s) → (app h i)⟪9⟫ = (app h (dom s))⟪9⟫ ∨ (app h i)⟪9⟫ ∈ (app h (dom s))⟪9⟫
  low : ∀ i, i ∈ succ (dom s) → i ≠ ∅ → LowM Γ (app ν (rst s i)) (rst s i) (app h (dom s))⟪1⟫ (app (app h (dom s))⟪2⟫ i) (app (app h (dom s))⟪2⟫ (app l (rst s i)))
  stp : ∀ m, dom s = succ m → ItStp D Γ s m (app h m) (app h (app l s)) (app h (dom s))

theorem itInv_iff {A B D Γ Z c Y ν l s h : V} : ItInv A B D Γ Z c Y ν l s h ↔ IsFn h (succ (dom s)) ∧ GE A B (app h (dom s))⟪1⟫ (app h (dom s))⟪0⟫ ∧
    IsFunc (app h (dom s))⟪2⟫ (succ (dom s)) (app (app h (dom s))⟪1⟫ Y) ∧
    (∀ i, i ∈ succ (dom s) → Rec A B D Γ Z c (app h i)⟪3⟫ (app h i)⟪4⟫ (app h i)⟪5⟫ (app h i)⟪6⟫ (app h i)⟪7⟫ (app h i)⟪8⟫ (app h i)⟪9⟫) ∧
    (∀ i, i ∈ succ (dom s) → RelM D Γ (app ν (rst s i)) (app h (dom s))⟪0⟫ (app h (dom s))⟪1⟫ (app (app h (dom s))⟪2⟫ i) (app h i)⟪3⟫ (app h i)⟪7⟫ (app h i)⟪8⟫
      (app h i)⟪9⟫) ∧
    (∀ i, i ∈ succ (dom s) → (app h i)⟪9⟫ = (app h (dom s))⟪9⟫ ∨ (app h i)⟪9⟫ ∈ (app h (dom s))⟪9⟫) ∧
    (∀ i, i ∈ succ (dom s) → i ≠ ∅ → LowM Γ (app ν (rst s i)) (rst s i) (app h (dom s))⟪1⟫ (app (app h (dom s))⟪2⟫ i) (app (app h (dom s))⟪2⟫ (app l (rst s i)))) ∧
    ∀ m, dom s = succ m → ItStp D Γ s m (app h m) (app h (app l s)) (app h (dom s)) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

@[defn] protected theorem DP.itInv {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) (h₁₀ : DT f₁₀) :
    DP fun c => ItInv (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) (f₁₀ c) := (by prove_def : DP fun c => _).congr fun _ => itInv_iff

theorem IsFn.exists_isFunc {h k : V} (hh : IsFn h k) (x : V) : ∃ X, x ∈ X ∧ IsFunc h k X :=
  ⟨repl k (app h) ∪ upair x x, by simp, hh.isFunc fun i hi => mem_union.2 (.inl ((mem_repl (by prove_def)).2 ⟨i, hi, rfl⟩))⟩

theorem app_vc' {k : ℕ} (c : Fin k → V) (i : ℕ) (hi : i < k) : app (vc c) (num i) = c ⟨i, hi⟩ := app_vc c ⟨i, hi⟩

namespace MSys

variable {A B D Γ Z R c c' S ν l Y : V} (h : MSys A B D Γ Z R c c' S ν l Y)

include h

/-- The first round. -/
theorem exists_root : ∃ h₀, ItInv A B D Γ Z c Y ν l ∅ h₀ := by
  have hA := h.mc.mdl
  have hcA := h.c_mem_A
  have hcl := h.mc.lvlc
  obtain ⟨g₀, hg₀, hν⟩ := h.root
  obtain ⟨F₀, hF₀, hF1, hF2⟩ := hA.exists_fun (R := fun _ c => c 2 = c 0) (by prove_dl) (c := ![c]) (forall_vecCons hcA forall_vecEmpty) h.Z_mem_A (hA.isLvl_nx hcA).mem
    fun x _ => ⟨c, hA.mem_nx hcA, rfl⟩
  have hF2 : ∀ x, x ∈ Z → app F₀ x = c := hF2
  have hFY : F₀ ∈ Y := (h.Y_iff F₀ hF₀).2 (hF1.isFn.isFunc fun x hx => by rw [hF2 x hx]; exact mem_succ.2 (.inr rfl))
  have hg₀c := hcl.trans _ h.mc.Z_mem_c _ hg₀
  have hc2 := isLvl_nx₂ hA hcA
  have hsub : ∀ {x}, x ∈ c → x ∈ nx₂ A c := fun hx => nx_sub_nx₂ hA hcA _ (nx_sub hA hcl _ hx)
  have ha := hc2.tu_mem (hsub hg₀c) (nx_sub_nx₂ hA hcA _ (hA.mem_nx hcA)) (hsub h.mc.D_mem_c) (hsub h.mc.Γ_mem_c)
  obtain ⟨K, hBK, hK⟩ := h.mc.wd.2 _ hc2 (hsub h.mc.D_mem_c) _ ha B h.B_mem
  obtain ⟨K', hK', hKK'⟩ := h.mc.wd.exists_gl hA hK.1
  obtain ⟨G, hG, hK'G⟩ := h.mc.wd.exists_gl hA hK'.1.mem
  have hid : ∀ {x}, x ∈ A → app (lam A fun x => x) x = x := fun hx => app_lam (F := fun x => x) hx
  have hge := GE.refl hA h.B_mem_A
  let w : V := Tp K' (nx₃ A c) (tu g₀ c D Γ)
  have hc3 := isLvl_nx₃ hA hcA
  have hsub3 := nx₂_sub_nx₃ hA hcA
  have hw : w ∈ A := Tp_mem hA hc3 (fun x hx => hsub3 _ (hsub (hcl.trans _ (hcl.trans _ h.mc.D_mem_c _ hK'.1.mem) _ hx))) (hA.trans _ h.D_mem_A _ hK'.1.mem) (hsub3 _ ha)
  have hwG : w ∈ G := hG.1.full _ hK'G _ (h.mc.gl.1.full _ hK'.1.mem _ hw (Tp_subset _ _ _)) (Tp_subset _ _ _)
  have h0 := isFunc_snoc (M := Y) (x := F₀) (mem_FinSeq_dom (empty_mem_FinSeq Y)).2 hFY
  have h0' : app (snoc ∅ F₀) ∅ = F₀ := by have := app_snoc_last (mem_FinSeq_dom (empty_mem_FinSeq Y)).2 hFY; rwa [dom_empty] at this
  let st : V := vc ![A, lam A fun x => x, snoc ∅ F₀, A, lam A fun x => x, g₀, K, K', w, G]
  have hf : ∀ (i : ℕ) (hi : i < 10), st⟪i⟫ = ![A, lam A fun x => x, snoc ∅ F₀, A, lam A fun x => x, g₀, K, K', w, G] ⟨i, hi⟩ := fun i hi => app_vc' _ i hi
  have e0 : st⟪0⟫ = A := (hf 0 (by decide)).trans rfl
  have e1 : st⟪1⟫ = lam A fun x => x := (hf 1 (by decide)).trans rfl
  have e2 : st⟪2⟫ = snoc ∅ F₀ := (hf 2 (by decide)).trans rfl
  have e3 : st⟪3⟫ = A := (hf 3 (by decide)).trans rfl
  have e4 : st⟪4⟫ = lam A fun x => x := (hf 4 (by decide)).trans rfl
  have e5 : st⟪5⟫ = g₀ := (hf 5 (by decide)).trans rfl
  have e6 : st⟪6⟫ = K := (hf 6 (by decide)).trans rfl
  have e7 : st⟪7⟫ = K' := (hf 7 (by decide)).trans rfl
  have e8 : st⟪8⟫ = w := (hf 8 (by decide)).trans rfl
  have e9 : st⟪9⟫ = G := (hf 9 (by decide)).trans rfl
  generalize st = st at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  have h1 := (mem_FinSeq_dom (empty_mem_FinSeq (upair st st))).2
  have h2 : app (snoc ∅ st) ∅ = st := by have := app_snoc_last h1 (show st ∈ upair st st by simp); rwa [dom_empty] at this
  have h3 : ∀ {i : V}, i ∈ succ ∅ → i = ∅ := fun hi => (mem_succ.1 hi).resolve_left (notMem_empty _)
  refine ⟨snoc ∅ st, ⟨(isFunc_snoc h1 (by simp)).isFn, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi hi0 => ?_, fun m hm => ?_⟩⟩ <;> rw [dom_empty] at *
  · rw [h2, e0, e1]; exact hge
  · rw [h2, e1, e2, hid h.Y_mem]; exact h0
  · obtain rfl := h3 hi
    rw [h2, e3, e4, e5, e6, e7, e8, e9]
    unfold SetModel.Rec
    rw [hid h.Z_mem_A, hid h.D_mem_A, hid hcA, hid h.Γ_mem_A]
    exact ⟨hge, hg₀, hBK, hKK', hK', hK'G, hG, hK, ⟨h.mc.hgt hg₀c, rfl⟩, hwG⟩
  · obtain rfl := h3 hi
    rw [h2, e0, e1, e2, e3, e7, e8, e9, h0', rst_empty]
    unfold SetModel.RelM
    rw [hid h.D_mem_A, hid h.Γ_mem_A, hid (h.U_mem_A (empty_mem_FinSeq S))]
    refine ⟨.refl (hA.trans _ h.D_mem_A _ hG.1.mem), hG.1.mem, _, hν, fun f hf => ?_⟩
    obtain rfl : f = g₀ := by simpa using hf
    rw [hF2 f hg₀]; exact ⟨h.mc.hgt hg₀c, rfl⟩
  · obtain rfl := h3 hi; exact .inl rfl
  · exact (hi0 (h3 hi)).elim
  · exact (succ_ne_empty m hm.symm).elim

end MSys

end SetModel
