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

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The value of a round at the number `i`. -/
local notation:max st "⟪" i "⟫" => app st (num i)

section ZF

variable [IsZF V]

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
  root : (app h ∅)⟪0⟫ = (app h ∅)⟪3⟫ ∧ (app h ∅)⟪1⟫ = (app h ∅)⟪4⟫

theorem itInv_iff {A B D Γ Z c Y ν l s h : V} : ItInv A B D Γ Z c Y ν l s h ↔ IsFn h (succ (dom s)) ∧ GE A B (app h (dom s))⟪1⟫ (app h (dom s))⟪0⟫ ∧
    IsFunc (app h (dom s))⟪2⟫ (succ (dom s)) (app (app h (dom s))⟪1⟫ Y) ∧
    (∀ i, i ∈ succ (dom s) → Rec A B D Γ Z c (app h i)⟪3⟫ (app h i)⟪4⟫ (app h i)⟪5⟫ (app h i)⟪6⟫ (app h i)⟪7⟫ (app h i)⟪8⟫ (app h i)⟪9⟫) ∧
    (∀ i, i ∈ succ (dom s) → RelM D Γ (app ν (rst s i)) (app h (dom s))⟪0⟫ (app h (dom s))⟪1⟫ (app (app h (dom s))⟪2⟫ i) (app h i)⟪3⟫ (app h i)⟪7⟫ (app h i)⟪8⟫
      (app h i)⟪9⟫) ∧
    (∀ i, i ∈ succ (dom s) → (app h i)⟪9⟫ = (app h (dom s))⟪9⟫ ∨ (app h i)⟪9⟫ ∈ (app h (dom s))⟪9⟫) ∧
    (∀ i, i ∈ succ (dom s) → i ≠ ∅ → LowM Γ (app ν (rst s i)) (rst s i) (app h (dom s))⟪1⟫ (app (app h (dom s))⟪2⟫ i) (app (app h (dom s))⟪2⟫ (app l (rst s i)))) ∧
    (∀ m, dom s = succ m → ItStp D Γ s m (app h m) (app h (app l s)) (app h (dom s))) ∧ (app h ∅)⟪0⟫ = (app h ∅)⟪3⟫ ∧ (app h ∅)⟪1⟫ = (app h ∅)⟪4⟫ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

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
  refine ⟨snoc ∅ st, ⟨(isFunc_snoc h1 (by simp)).isFn, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi hi0 => ?_, fun m hm => ?_, by rw [h2, e0, e1, e3, e4]; exact ⟨rfl, rfl⟩⟩⟩ <;> rw [dom_empty] at *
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

/-! ### The records of the nodes -/

/-- The record `r(s)` of every finite sequence `s`: the last round for `s`. -/
structure Nodes (A B D Γ Z c S Y ν l r : V) : Prop where
  root : (app r ∅)⟪0⟫ = (app r ∅)⟪3⟫ ∧ (app r ∅)⟪1⟫ = (app r ∅)⟪4⟫
  ge : ∀ s, s ∈ FinSeq S → GE A B (app r s)⟪1⟫ (app r s)⟪0⟫
  func : ∀ s, s ∈ FinSeq S → IsFunc (app r s)⟪2⟫ (succ (dom s)) (app (app r s)⟪1⟫ Y)
  recs : ∀ s, s ∈ FinSeq S → Rec A B D Γ Z c (app r s)⟪3⟫ (app r s)⟪4⟫ (app r s)⟪5⟫ (app r s)⟪6⟫ (app r s)⟪7⟫ (app r s)⟪8⟫ (app r s)⟪9⟫
  rel : ∀ s, s ∈ FinSeq S → ∀ i, i ∈ succ (dom s) → RelM D Γ (app ν (rst s i)) (app r s)⟪0⟫ (app r s)⟪1⟫ (app (app r s)⟪2⟫ i) (app r (rst s i))⟪3⟫ (app r (rst s i))⟪7⟫
    (app r (rst s i))⟪8⟫ (app r (rst s i))⟪9⟫
  low : ∀ s, s ∈ FinSeq S → ∀ i, i ∈ succ (dom s) → i ≠ ∅ →
    LowM Γ (app ν (rst s i)) (rst s i) (app r s)⟪1⟫ (app (app r s)⟪2⟫ i) (app (app r s)⟪2⟫ (app l (rst s i)))
  stp : ∀ s, s ∈ FinSeq S → ∀ m, dom s = succ m → ItStp D Γ s m (app r (rst s m)) (app r (rst s (app l s))) (app r s)

theorem rst_mem_FinSeq {S s i : V} (hs : s ∈ FinSeq S) (hi : i ∈ succ (dom s)) : rst s i ∈ FinSeq S ∧ dom (rst s i) = i := by
  obtain ⟨hk, hsf⟩ := mem_FinSeq_dom hs
  have h1 := hsf.rst (show i ⊆ dom s by
    rcases mem_succ.1 hi with h1 | rfl
    exacts [(isOrd_of_mem_omega hk).1 _ h1, fun _ hz => hz])
  exact ⟨mem_FinSeq.2 ⟨i, isOrd_omega.1 _ (succ_mem_omega hk) _ hi, h1⟩, h1.dom_eq⟩

end ZF

section ZFC

variable [IsZFC V]

namespace MSys

variable {A B D Γ Z R c c' S ν l Y : V} (h : MSys A B D Γ Z R c c' S ν l Y)

include h

/-- The rounds for `s` can be extended by a round for `s ⌢ a`. -/
theorem exists_next {s H₀ a : V} (hs : s ∈ FinSeq S) (hh : ItInv A B D Γ Z c Y ν l s H₀) (ha : a ∈ S) : ∃ x, ItInv A B D Γ Z c Y ν l (snoc s a) (snoc H₀ x) := by
  obtain ⟨hk, hsf⟩ := mem_FinSeq_dom hs
  have hs' := snoc_mem_FinSeq hs ha
  have hd := dom_snoc hs ha
  have hrst : ∀ {i}, i ∈ succ (dom s) → rst (snoc s a) i = rst s i := fun {i} hi => rst_snoc_of_subset hs ha <| by
    rcases mem_succ.1 hi with h1 | rfl
    exacts [(isOrd_of_mem_omega hk).1 _ h1, fun _ hz => hz]
  have hself : rst (snoc s a) (succ (dom s)) = snoc s a := (isFunc_snoc hsf ha).rst_self
  have hl : app l (snoc s a) ∈ succ (dom s) := hd ▸ h.l_mem _ hs' (hd ▸ succ_ne_empty _)
  obtain ⟨M', j', u', O', e', g', K₁, K₁', w', G', C, W, E, v, H, T, C', W', E', v', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    h.step (O := fun i => (app H₀ i)⟪3⟫) (e := fun i => (app H₀ i)⟪4⟫) (g := fun i => (app H₀ i)⟪5⟫) (K := fun i => (app H₀ i)⟪6⟫) (K' := fun i => (app H₀ i)⟪7⟫)
      (w := fun i => (app H₀ i)⟪8⟫) (G := fun i => (app H₀ i)⟪9⟫) hs' hd hk hh.ge hh.func hh.recs (fun i hi => by rw [hrst hi]; exact hh.rel i hi) hh.mono
      (fun i hi hi0 => by rw [hrst hi]; exact hh.low i hi hi0)
  let st : V := vc ![M', j', u', O', e', g', K₁, K₁', w', G', C, W, E, v, H, T, C', W', E', v']
  have hf : ∀ (i : ℕ) (hi : i < 20), st⟪i⟫ = ![M', j', u', O', e', g', K₁, K₁', w', G', C, W, E, v, H, T, C', W', E', v'] ⟨i, hi⟩ := fun i hi => app_vc' _ i hi
  have e0 : st⟪0⟫ = M' := (hf 0 (by decide)).trans rfl
  have e1 : st⟪1⟫ = j' := (hf 1 (by decide)).trans rfl
  have e2 : st⟪2⟫ = u' := (hf 2 (by decide)).trans rfl
  have e3 : st⟪3⟫ = O' := (hf 3 (by decide)).trans rfl
  have e4 : st⟪4⟫ = e' := (hf 4 (by decide)).trans rfl
  have e5 : st⟪5⟫ = g' := (hf 5 (by decide)).trans rfl
  have e6 : st⟪6⟫ = K₁ := (hf 6 (by decide)).trans rfl
  have e7 : st⟪7⟫ = K₁' := (hf 7 (by decide)).trans rfl
  have e8 : st⟪8⟫ = w' := (hf 8 (by decide)).trans rfl
  have e9 : st⟪9⟫ = G' := (hf 9 (by decide)).trans rfl
  have e10 : st⟪10⟫ = C := (hf 10 (by decide)).trans rfl
  have e11 : st⟪11⟫ = W := (hf 11 (by decide)).trans rfl
  have e12 : st⟪12⟫ = E := (hf 12 (by decide)).trans rfl
  have e13 : st⟪13⟫ = v := (hf 13 (by decide)).trans rfl
  have e14 : st⟪14⟫ = H := (hf 14 (by decide)).trans rfl
  have e15 : st⟪15⟫ = T := (hf 15 (by decide)).trans rfl
  have e16 : st⟪16⟫ = C' := (hf 16 (by decide)).trans rfl
  have e17 : st⟪17⟫ = W' := (hf 17 (by decide)).trans rfl
  have e18 : st⟪18⟫ = E' := (hf 18 (by decide)).trans rfl
  have e19 : st⟪19⟫ = v' := (hf 19 (by decide)).trans rfl
  clear hf
  generalize st = st at e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19
  obtain ⟨X, hX, hhX⟩ := hh.fn.exists_isFunc st
  have hold : ∀ {i}, i ∈ succ (dom s) → app (snoc H₀ st) i = app H₀ i := fun hi => app_snoc_of_mem hhX hX hi
  have hnew : app (snoc H₀ st) (succ (dom s)) = st := app_snoc_last hhX hX
  have hcase : ∀ {i : V}, i ∈ succ (succ (dom s)) → i ∈ succ (dom s) ∨ i = succ (dom s) := fun hi => mem_succ.1 hi
  refine ⟨st, ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi hi0 => ?_, fun m hm => ?_, by rw [hold ((isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hk)).2 fun z hz => (notMem_empty z hz).elim)]; exact hh.root⟩⟩ <;> rw [hd] at *
  · exact (isFunc_snoc hhX hX).isFn
  · rw [hnew, e0, e1]; exact h3
  · rw [hnew, e1, e2]; exact h4
  · rcases hcase hi with hi | rfl
    · rw [hold hi]; exact hh.recs i hi
    · rw [hnew, e3, e4, e5, e6, e7, e8, e9]; exact h5
  · rw [hnew, e0, e1, e2]
    rcases hcase hi with hi | rfl
    · rw [hold hi]; exact (h7 i hi).1
    · rw [hnew, hself, e3, e7, e8, e9]; exact h6
  · rw [hnew, e9]
    rcases hcase hi with hi | rfl
    · rw [hold hi]; exact .inr (h7 i hi).2
    · rw [hnew, e9]; exact .inl rfl
  · rw [hnew, e1, e2]
    rcases hcase hi with hi | rfl
    · exact h9 i hi hi0
    · rw [hself]; exact h8
  · obtain rfl : dom s = m := succ_inj hm
    rw [hnew, hold (mem_succ.2 (.inr rfl)), hold hl]
    refine ⟨?_, ?_⟩
    · rw [e3, e4, e5, e10, e11, e12, e13, e14, e15]; exact h1
    · rw [e0, e1, e2, e3, e4, e9, e14, e15, e16, e17, e18, e19]; exact h2

/-- **The rounds for all finite sequences.** -/
theorem exists_iterations : ∃ F, IsFn F (FinSeq S) ∧ ∀ s, s ∈ FinSeq S → ItInv A B D Γ Z c Y ν l s (app F s) ∧ ∀ a, a ∈ S → ∃ x, app F (snoc s a) = snoc (app F s) x := by
  obtain ⟨h₀, h0⟩ := h.exists_root
  obtain ⟨F, hF, -, h1⟩ := exists_seq_rec (S := S) (h₀ := h₀) (P := fun s h => ItInv A B D Γ Z c Y ν l s h) (by prove_def) h0 fun s hs H₀ hh a ha => h.exists_next hs hh ha
  exact ⟨F, hF, h1⟩

end MSys

theorem MSys.exists_nodes {A B D Γ Z R c c' S ν l Y : V} (h : MSys A B D Γ Z R c c' S ν l Y) : ∃ r, Nodes A B D Γ Z c S Y ν l r := by
  obtain ⟨F, hF, h1⟩ := h.exists_iterations
  -- the rounds for `s` are the last rounds for the restrictions of `s`
  have key : ∀ s, s ∈ FinSeq S → ∀ i, i ∈ succ (dom s) → app (app F s) i = app (app F (rst s i)) i := by
    have h2 : ∀ k, k ∈ (omega : V) → ∀ s, IsFunc s k S → ∀ i, i ∈ succ k → app (app F s) i = app (app F (rst s i)) i := fun k hk => by
      refine omega_induction (P := fun k => ∀ s, IsFunc s k S → ∀ i, i ∈ succ k → app (app F s) i = app (app F (rst s i)) i) (by prove_def)
        (fun s hs i hi => ?_) (fun k hk ih s hs i hi => ?_) hk
      · obtain rfl : i = ∅ := (mem_succ.1 hi).resolve_left (notMem_empty _)
        rw [hs.rst_self]
      · rcases mem_succ.1 hi with hi | rfl
        · have hsub : k ⊆ succ k := fun z hz => mem_succ.2 (.inl hz)
          have hsk := hs.rst hsub
          have ha := hs.app_mem (mem_succ.2 (.inr rfl))
          have hsF : rst s k ∈ FinSeq S := mem_FinSeq.2 ⟨k, hk, hsk⟩
          have e : s = snoc (rst s k) (app s k) := hs.isFn.ext (isFunc_snoc hsk ha).isFn fun i hi => by
            rcases mem_succ.1 hi with hi | rfl
            · rw [app_snoc_of_mem hsk ha hi, hs.app_rst hsub hi]
            · rw [app_snoc_last hsk ha]
          obtain ⟨x, hx⟩ := (h1 _ hsF).2 _ ha
          have h3 := (h1 _ hsF).1.fn
          rw [hsk.dom_eq] at h3
          obtain ⟨X, hX, h4⟩ := h3.exists_isFunc x
          have hik : i ⊆ k := by
            rcases mem_succ.1 hi with h5 | rfl
            exacts [(isOrd_of_mem_omega hk).1 _ h5, fun _ hz => hz]
          rw [← e] at hx
          rw [hx, app_snoc_of_mem h4 hX hi, ih _ hsk i hi, rst_rst hik]
        · rw [hs.rst_self]
    exact fun s hs => h2 _ (mem_FinSeq_dom hs).1 s (mem_FinSeq_dom hs).2
  let r : V := lam (FinSeq S) fun s => app (app F s) (dom s)
  have hr : ∀ {s}, s ∈ FinSeq S → app r s = app (app F s) (dom s) := fun hs => app_lam (F := fun s => app (app F s) (dom s)) hs
  have hr' : ∀ {s i}, s ∈ FinSeq S → i ∈ succ (dom s) → app (app F s) i = app r (rst s i) := fun {s i} hs hi => by
    rw [hr (rst_mem_FinSeq hs hi).1, (rst_mem_FinSeq hs hi).2, key s hs i hi]
  refine ⟨r, ?_, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_, fun s hs i hi => ?_, fun s hs i hi hi0 => ?_, fun s hs m hm => ?_⟩
  · have h2 := (h1 _ (empty_mem_FinSeq S)).1.root
    rw [hr (empty_mem_FinSeq S), dom_empty]; exact h2
  · rw [hr hs]; exact (h1 s hs).1.ge
  · rw [hr hs]; exact (h1 s hs).1.func
  · rw [hr hs]; exact (h1 s hs).1.recs _ (mem_succ.2 (.inr rfl))
  · rw [hr hs, ← hr' hs hi]; exact (h1 s hs).1.rel i hi
  · rw [hr hs]; exact (h1 s hs).1.low i hi hi0
  · have hm' : m ∈ succ (dom s) := mem_succ.2 (.inl (hm ▸ mem_succ.2 (.inr rfl)))
    have hl : app l s ∈ succ (dom s) := mem_succ.2 (.inl (h.l_mem s hs (hm ▸ succ_ne_empty m)))
    rw [hr hs, ← hr' hs hm', ← hr' hs hl]; exact (h1 s hs).1.stp m hm

end ZFC

end SetModel
