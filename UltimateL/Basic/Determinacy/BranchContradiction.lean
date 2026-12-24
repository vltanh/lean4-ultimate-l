module

public import UltimateL.Basic.Determinacy.BranchStages
public import UltimateL.Basic.Determinacy.Interleaving

/-!
# No branch of the construction gives two descending sequences

Let `x` be a sequence of length `ω`, and let `M_n`, `O_n` be the models of the construction for `x ↾ n`. The predecessor of `O_{n+1}` in the iteration tree is `O_l`,
`l = l(x ↾ (n + 1))`, and the predecessor of `M_{n+1}` is `M_n`.

* `Nodes.false_of_descending`: there are no ordinals `a_n` of `M_n` and `b_n` of `O_n` such that `a_{n+1}` is smaller than the image of `a_n`, and `b_{n+1}` is smaller than the
  image of `b_l`, with `a_0 = b_0`. Otherwise the levels `q(a_n)`, `q(b_{n+1})` of a ladder form a continuously ill-founded sequence.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Lemma 2.8 and Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The value of a record at the number `i`. -/
local notation:max st "⟪" i "⟫" => app st (num i)

section ZF

variable [IsZF V]

/-- Two models with the same subsets of `G` have the same subsets of the elements `K` of `G`. -/
theorem pow_inter_mem {O M D₁ G K : V} (hM : IsTrans M) (hD : IsLvl M D₁) (hG : IsLvl O G) (hag : AgP O M G) (hGD : G ∈ D₁) (hK : K ∈ G) : power K ∩ D₁ ∈ G := by
  rw [show power K ∩ D₁ = power K ∩ G from SetModel.ext fun y => ?_]
  · exact hG.pow _ hK
  · rw [mem_inter, mem_inter]
    refine and_congr_right fun hy => ⟨fun h1 => ?_, fun h1 => hD.trans _ hGD _ h1⟩
    have hy := mem_power.1 hy
    exact hG.full _ hK _ ((hag.2.2 y fun z hz => hG.trans _ hK _ (hy z hz)).2 (hM _ hD.mem _ h1)) hy

end ZF

section ZFC

variable [IsZFC V]

section

variable {A B D Γ Z R c c' S ν l Y I q r x : V}

local notation:max "𝓡(" n ")" => app r (rst x n)

namespace Nodes

/-- The two ultrapowers of the round `n + 1` for the sequence `x`. -/
theorem link (hr : Nodes A B D Γ Z c S Y ν l r) (h : MSys A B D Γ Z R c c' S ν l Y) (hx : IsFunc x omega S) {k : V} (hk : k ∈ (omega : V)) :
    app l (rst x (succ k)) ∈ succ k ∧ ItStp D Γ (rst x (succ k)) k 𝓡(k) 𝓡(app l (rst x (succ k))) 𝓡(succ k) := by
  have hs : rst x (succ k) ∈ FinSeq S := mem_FinSeq.2 ⟨_, succ_mem_omega hk, hx.rst (mem_omega_subset (succ_mem_omega hk))⟩
  have hd : dom (rst x (succ k)) = succ k := (hx.rst (mem_omega_subset (succ_mem_omega hk))).dom_eq
  have hl : app l (rst x (succ k)) ∈ succ k := by have := h.l_mem _ hs (by rw [hd]; exact succ_ne_empty k); rwa [hd] at this
  have h1 := hr.stp _ hs k hd
  rw [rst_rst fun z hz => mem_succ.2 (.inl hz), rst_rst ((isOrd_of_mem_omega (succ_mem_omega hk)).1 _ hl)] at h1
  exact ⟨hl, h1⟩

theorem mem_seq (hx : IsFunc x omega S) {k : V} (hk : k ∈ (omega : V)) : rst x k ∈ FinSeq S ∧ dom (rst x k) = k := by
  have h1 := hx.rst (mem_omega_subset hk)
  exact ⟨mem_FinSeq.2 ⟨_, hk, h1⟩, h1.dom_eq⟩

/-- **The contradiction from two descending sequences.** -/
theorem false_of_descending (hr : Nodes A B D Γ Z c S Y ν l r) (h : MSys A B D Γ Z R c c' S ν l Y) (hq : Lad A D I q) (hx : IsFunc x omega S) {a b : V}
    (h0 : app a ∅ = app b ∅) (h0' : app a ∅ ∈ app 𝓡(∅)⟪1⟫ I)
    (ha : ∀ k, k ∈ (omega : V) → app a (succ k) ∈ app (ultEmb 𝓡(k)⟪0⟫ 𝓡(succ k)⟪15⟫ 𝓡(succ k)⟪19⟫) (app a k))
    (hb : ∀ k, k ∈ (omega : V) → app b (succ k) ∈ app (ultEmb 𝓡(app l (rst x (succ k)))⟪3⟫ 𝓡(app l (rst x (succ k)))⟪6⟫ 𝓡(succ k)⟪13⟫) (app b (app l (rst x (succ k))))) :
    False := by
  have hA := h.mc.mdl
  have hD := h.mc.wd.1
  have hsω : ∀ {k}, k ∈ (omega : V) → succ k ∈ (omega : V) := fun hk => succ_mem_omega hk
  have hroot := hr.root
  rw [show (∅ : V) = rst x ∅ from (rst_empty x).symm] at hroot
  -- the models and the maps
  have hge : ∀ {k}, k ∈ (omega : V) → GE A B 𝓡(k)⟪1⟫ 𝓡(k)⟪0⟫ := fun hk => hr.ge _ (mem_seq hx hk).1
  have hrec : ∀ {k}, k ∈ (omega : V) → Rec A B D Γ Z c 𝓡(k)⟪3⟫ 𝓡(k)⟪4⟫ 𝓡(k)⟪5⟫ 𝓡(k)⟪6⟫ 𝓡(k)⟪7⟫ 𝓡(k)⟪8⟫ 𝓡(k)⟪9⟫ := fun hk => hr.recs _ (mem_seq hx hk).1
  have hrel : ∀ {k i}, k ∈ (omega : V) → i ∈ succ k → AgP 𝓡(i)⟪3⟫ 𝓡(k)⟪0⟫ 𝓡(i)⟪9⟫ ∧ 𝓡(i)⟪9⟫ ∈ app 𝓡(k)⟪1⟫ D := fun {k i} hk hi => by
    obtain ⟨hs, hd⟩ := mem_seq hx hk
    have h1 := hr.rel _ hs i (hd.symm ▸ hi)
    rw [rst_rst (by rcases mem_succ.1 hi with h2 | rfl; exacts [(isOrd_of_mem_omega hk).1 _ h2, fun _ hz => hz])] at h1
    exact ⟨h1.1, h1.2.1⟩
  have hlk := fun {k} (hk : k ∈ (omega : V)) => hr.link h hx hk
  have hlω : ∀ {k}, k ∈ (omega : V) → app l (rst x (succ k)) ∈ (omega : V) := fun hk => isOrd_omega.1 _ (hsω hk) _ (hlk hk).1
  have hGl : ∀ {k}, k ∈ (omega : V) → GL 𝓡(k)⟪3⟫ 𝓡(k)⟪9⟫ := fun hk => by
    obtain ⟨h1, -, -, -, -, -, h2, -⟩ := hrec hk
    have h3 := h1.emb.map_GL hA h1.mdl hD
    exact (GL.iff_of_mem h1.mdl.trans h3.1 h2.1.mem).2 h2
  -- the good levels of the two rows
  have hDa : ∀ {k}, k ∈ (omega : V) → GL (app 𝓡(succ k)⟪4⟫ D) 𝓡(succ k)⟪14⟫ := fun {k} hk => by
    obtain ⟨-, ⟨h1, h2, -, -, -, -, h3, h4⟩, -, -, -, -, h5, -⟩ := hlk hk
    have h6 := hge hk
    have h7 := (hrec (hsω hk)).1
    have h8 := (h1.gl_iff h2 h4).2 ((GL.iff_of_mem h6.mdl.trans h1.hD.1 h3.1.mem).2 h3)
    have h9 := h7.emb.map_GL hA h7.mdl hD
    exact (GL.iff_of_mem h7.mdl.trans h9.1 (h9.1.trans _ (hrec (hsω hk)).2.2.2.2.2.2.1.1.mem _ h5)).1 h8
  have hDb : ∀ {k}, k ∈ (omega : V) → GL (app 𝓡(succ k)⟪1⟫ D) 𝓡(succ k)⟪9⟫ := fun {k} hk => by
    obtain ⟨-, -, h1, h2, -, -, -, h4⟩ := hlk hk
    have h6 := hge (hsω hk)
    have h9 := h6.emb.map_GL hA h6.mdl hD
    exact (GL.iff_of_mem h6.mdl.trans h9.1 (hrel (hsω hk) (mem_succ.2 (.inr rfl))).2).1 ((h1.gl_iff h2 h4).2 (hGl (hsω hk)))
  -- the levels of the ladder
  have hqM : ∀ {k}, k ∈ (omega : V) → Lad 𝓡(k)⟪0⟫ (app 𝓡(k)⟪1⟫ D) (app 𝓡(k)⟪1⟫ I) (app 𝓡(k)⟪1⟫ q) := fun hk => hq.map hA hD (hge hk).emb (hge hk).mdl
  have hqO : ∀ {k}, k ∈ (omega : V) → Lad 𝓡(k)⟪3⟫ (app 𝓡(k)⟪4⟫ D) (app 𝓡(k)⟪4⟫ I) (app 𝓡(k)⟪4⟫ q) := fun hk => hq.map hA hD (hrec hk).1.emb (hrec hk).1.mdl
  -- one round
  have st1 : ∀ {k}, k ∈ (omega : V) → app b (app l (rst x (succ k))) ∈ app 𝓡(app l (rst x (succ k)))⟪4⟫ I → ∀ Qm, IsTrans Qm → app 𝓡(k)⟪1⟫ D ∈ Qm → _ := fun {k} hk h1 Qm h2 h3 =>
    (hlk hk).2.1.1.stage (Qm := Qm) (hlk hk).2.1.2.1 hq hA hD (hrec (hlω hk)).1 ((hlk hk).2.1.2.2.1 ▸ (hrec (hsω hk)).1.emb) (hrec (hlω hk)).2.2.2.2.2.2.2.1.1 h1 (hb k hk) h2 h3
      (Dm := 𝓡(succ k)⟪14⟫) ((hlk hk).2.1.2.2.1 ▸ hDa hk)
  have st2 : ∀ {k}, k ∈ (omega : V) → app a k ∈ app 𝓡(k)⟪1⟫ I → ∀ Qm, IsTrans Qm → app 𝓡(succ k)⟪4⟫ D ∈ Qm → _ := fun {k} hk h1 Qm h2 h3 =>
    (hlk hk).2.2.1.stage (Qm := Qm) (hlk hk).2.2.2.1 hq hA hD (hge hk) ((hlk hk).2.2.2.2.1 ▸ (hge (hsω hk)).emb)
      ((hge hk).emb.map_GL hA (hge hk).mdl hD |>.1.trans _ (hlk hk).2.1.2.2.2.2.2.2.1.1.mem _ (hlk hk).2.1.2.2.2.2.2.1) h1 (ha k hk) h2 h3
      (Dm := 𝓡(succ k)⟪9⟫) ((hlk hk).2.2.2.2.1 ▸ hDb hk)
  -- the sequences consist of elements of the images of `I`
  have haI : ∀ k, k ∈ (omega : V) → app a k ∈ app 𝓡(k)⟪1⟫ I := fun k hk => omega_induction (P := fun k => app a k ∈ app 𝓡(k)⟪1⟫ I) (by prove_def) h0'
    (fun k hk ih => by
      have h1 := (st2 hk ih _ (isTrans_tc (upair (app 𝓡(succ k)⟪4⟫ D) (app 𝓡(succ k)⟪4⟫ D))) (subset_tc _ _ (by simp))).1
      rwa [← (hlk hk).2.2.2.2.1] at h1) hk
  have hbI : ∀ k, k ∈ (omega : V) → app b k ∈ app 𝓡(k)⟪4⟫ I := fun k hk => by
    refine omega_induction (P := fun k => ∀ i, i ∈ succ k → app b i ∈ app 𝓡(i)⟪4⟫ I) (by prove_def) (fun i hi => ?_) (fun k hk ih i hi => ?_) hk k (mem_succ.2 (.inr rfl))
    · obtain rfl : i = ∅ := (mem_succ.1 hi).resolve_left (notMem_empty _)
      rw [← h0, ← hroot.2]; exact h0'
    · rcases mem_succ.1 hi with hi | rfl
      · exact ih i hi
      · have h1 := (st1 hk (ih _ (hlk hk).1) _ (isTrans_tc (upair (app 𝓡(k)⟪1⟫ D) (app 𝓡(k)⟪1⟫ D))) (subset_tc _ _ (by simp))).1
        rwa [← (hlk hk).2.1.2.2.1] at h1
  have tM := fun {k} (hk : k ∈ (omega : V)) => (hqM hk).tl _ (haI k hk)
  have tO := fun {k} (hk : k ∈ (omega : V)) => (hqO hk).tl _ (hbI k hk)
  have s1 := fun {k} (hk : k ∈ (omega : V)) => (st1 hk (hbI _ (hlω hk)) (app (app 𝓡(k)⟪1⟫ q) (app a k)) (tM hk).1.trans (tM hk).2.1).2
  have s2 := fun {k} (hk : k ∈ (omega : V)) => (st2 hk (haI _ hk) (app (app 𝓡(succ k)⟪4⟫ q) (app b (succ k))) (tO (hsω hk)).1.trans (tO (hsω hk)).2.1).2
  have e1 := fun {k} (hk : k ∈ (omega : V)) => (hlk hk).2.1.2.2.1
  have e2 := fun {k} (hk : k ∈ (omega : V)) => (hlk hk).2.2.2.2.1
  replace s1 := fun {k} (hk : k ∈ (omega : V)) => (e1 hk).symm ▸ s1 hk
  replace s2 := fun {k} (hk : k ∈ (omega : V)) => (e2 hk).symm ▸ s2 hk
  obtain ⟨L₁, -, hL₁⟩ := exists_fn (R := fun k L => HullP (iu 𝓡(app l (rst x (succ k)))⟪6⟫ 𝓡(succ k)⟪13⟫ (app (app 𝓡(app l (rst x (succ k)))⟪4⟫ q) (app b (app l (rst x (succ k))))))
    (app (app 𝓡(succ k)⟪4⟫ q) (app b (succ k))) 𝓡(succ k)⟪14⟫ L) (omega : V) (fun k hk => (s1 hk).2) (by unfold HullP HullW ImgW OmW TvW SnocW; prove_def)
  obtain ⟨L₂, -, hL₂⟩ := exists_fn (R := fun k L => HullP (iu 𝓡(succ k)⟪15⟫ 𝓡(succ k)⟪19⟫ (app (app 𝓡(k)⟪1⟫ q) (app a k)))
    (app (app 𝓡(succ k)⟪1⟫ q) (app a (succ k))) 𝓡(succ k)⟪9⟫ L) (omega : V) (fun k hk => (s2 hk).2) (by unfold HullP HullW ImgW OmW TvW SnocW; prove_def)
  -- the interleaved sequences
  obtain ⟨Q, hQ⟩ := exists_interleave (fun k => app (app 𝓡(k)⟪1⟫ q) (app a k))
    (fun k => app (app 𝓡(succ k)⟪4⟫ q) (app b (succ k))) (by prove_def) (by prove_def)
  obtain ⟨κ, hκ⟩ := exists_interleave (fun k => odi (app l (rst x (succ k))))
    (fun k => dbl k) (by prove_def) (by prove_def)
  obtain ⟨W, hW⟩ := exists_interleave (fun k => 𝓡(succ k)⟪11⟫)
    (fun k => 𝓡(succ k)⟪17⟫) (by prove_def) (by prove_def)
  obtain ⟨E, hE⟩ := exists_interleave (fun k => 𝓡(succ k)⟪12⟫)
    (fun k => 𝓡(succ k)⟪18⟫) (by prove_def) (by prove_def)
  obtain ⟨P, hP⟩ := exists_interleave (fun k => power 𝓡(app l (rst x (succ k)))⟪6⟫ ∩ app 𝓡(k)⟪1⟫ D)
    (fun k => power 𝓡(succ k)⟪15⟫ ∩ app 𝓡(succ k)⟪4⟫ D) (by prove_def) (by prove_def)
  obtain ⟨B', hB'⟩ := exists_interleave (fun k => 𝓡(app l (rst x (succ k)))⟪6⟫)
    (fun k => 𝓡(succ k)⟪15⟫) (by prove_def) (by prove_def)
  obtain ⟨C, hC⟩ := exists_interleave (fun k => 𝓡(succ k)⟪10⟫)
    (fun k => 𝓡(succ k)⟪16⟫) (by prove_def) (by prove_def)
  obtain ⟨Δ, hΔ⟩ := exists_interleave (fun k => 𝓡(succ k)⟪14⟫)
    (fun k => 𝓡(succ k)⟪9⟫) (by prove_def) (by prove_def)
  obtain ⟨N, hN⟩ := exists_interleave (fun k => iu 𝓡(app l (rst x (succ k)))⟪6⟫ 𝓡(succ k)⟪13⟫ (app (app 𝓡(app l (rst x (succ k)))⟪4⟫ q) (app b (app l (rst x (succ k))))))
    (fun k => iu 𝓡(succ k)⟪15⟫ 𝓡(succ k)⟪19⟫ (app (app 𝓡(k)⟪1⟫ q) (app a k))) (by prove_def) (by prove_def)
  obtain ⟨v, hv⟩ := exists_interleave (fun k => rst 𝓡(succ k)⟪13⟫ (prod (Fun (app (app 𝓡(app l (rst x (succ k)))⟪4⟫ q) (app b (app l (rst x (succ k))))) 𝓡(app l (rst x (succ k)))⟪6⟫) 𝓡(succ k)⟪10⟫))
    (fun k => rst 𝓡(succ k)⟪19⟫ (prod (Fun (app (app 𝓡(k)⟪1⟫ q) (app a k)) 𝓡(succ k)⟪15⟫) 𝓡(succ k)⟪16⟫)) (by prove_def) (by prove_def)
  obtain ⟨L, hL⟩ := exists_interleave (fun k => app L₁ k)
    (fun k => app L₂ k) (by prove_def) (by prove_def)
  -- the model with the index of a predecessor
  have hQl : ∀ {i}, i ∈ (omega : V) → app Q (odi i) = app (app 𝓡(i)⟪4⟫ q) (app b i) := fun hi => by
    rcases omega_cases hi with rfl | ⟨m, hm, rfl⟩
    · have h1 := (hQ ∅ empty_mem_omega).1
      rw [dbl_empty] at h1
      rw [odi_empty, h1, hroot.2, h0]
    · rw [odi_succ hm]; exact (hQ m hm).2
  -- the good levels increase
  have hΔ' : ∀ m, m ∈ (omega : V) → app Δ m ⊆ app Δ (succ m) := fun m hm => by
    obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
    · rw [(hΔ k hk).1, (hΔ k hk).2]; exact (hDb hk).1.trans _ (hlk hk).2.2.2.2.2.2.1
    · rw [← dbl_succ hk, (hΔ _ (hsω hk)).1, (hΔ k hk).2]
      obtain ⟨-, -, -, -, h1, h2, -, -⟩ := (hlk (hsω hk)).2.1
      exact (hDa (hsω hk)).1.trans _ ((hDa (hsω hk)).1.trans _ h2 _ h1)
  have hΔ'' : ∀ m, m ∈ (omega : V) → ∀ i, i ∈ m → app Δ i ⊆ app Δ m := fun m hm =>
    omega_induction (P := fun m => ∀ i, i ∈ m → app Δ i ⊆ app Δ m) (by prove_def) (fun i hi => (notMem_empty i hi).elim) (fun m hm ih i hi => by
      rcases mem_succ.1 hi with h1 | rfl
      · exact fun z hz => hΔ' m hm _ (ih i h1 _ hz)
      · exact hΔ' _ hm) hm
  -- the sets of the extenders belong to the good levels of their models
  have hPa : ∀ {k}, k ∈ (omega : V) → app P (dbl k) ∈ app Δ (odi (app l (rst x (succ k)))) := fun {k} hk => by
    rw [(hP k hk).1]
    have h1 := hrec (hlω hk)
    have h2 := hrel hk (hlk hk).1
    have h3 := pow_inter_mem (hge hk).mdl.trans ((hge hk).emb.map_GL hA (hge hk).mdl hD).1 (hGl (hlω hk)).1 h2.1 h2.2
      ((hGl (hlω hk)).1.trans _ h1.2.2.2.2.2.1 _ h1.2.2.2.1)
    rcases omega_cases (hlω hk) with h4 | ⟨m, hm, h4⟩ <;> rw [h4] at h3 ⊢
    · have h5 := (hΔ ∅ empty_mem_omega).1
      rw [dbl_empty] at h5
      rw [odi_empty, h5]
      obtain ⟨-, -, -, -, h6, h7, -, -⟩ := (hlk empty_mem_omega).2.1
      exact (hDa empty_mem_omega).1.trans _ ((hDa empty_mem_omega).1.trans _ h7 _ h6) _ h3
    · rw [odi_succ hm, (hΔ m hm).2]; exact h3
  have hPb : ∀ {k}, k ∈ (omega : V) → app P (succ (dbl k)) ∈ app Δ (dbl k) := fun {k} hk => by
    rw [(hP k hk).2, (hΔ k hk).1]
    obtain ⟨h1, h2, -, -, -, h3, h4, h5⟩ := (hlk hk).2.1
    have h6 := (hrec (hsω hk)).1
    exact pow_inter_mem h6.mdl.trans (h6.emb.map_GL hA h6.mdl hD).1 ((IsLvl.iff_of_mem (hge hk).mdl.trans h1.hD.1 h4.1.mem).2 h4.1) (h1.agP h2 h5) (hDa hk).1.mem h3
  have hill : CtsIll Q κ W E P B' C Δ N v L := by
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩ <;> obtain ⟨k, hk, rfl | rfl⟩ := dbl_cases hm
    · rw [(hQ k hk).1]; exact (tM hk).2.2.1
    · rw [(hQ k hk).2]; exact (tO (hsω hk)).2.2.1
    · obtain ⟨h1, -⟩ := s1 hk
      have hκ' := (hκ k hk).1
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΔ'' _ hm, fun _ => ?_⟩
      · rw [hκ']
        have h2 := (hlk hk).1
        rcases omega_cases (hlω hk) with h3 | ⟨i, hi, h3⟩ <;> rw [h3] at h2 ⊢
        · rw [odi_empty]; exact (isOrd_empty.mem_succ_iff (isOrd_of_mem_omega (dbl_mem hk))).2 fun z hz => (notMem_empty z hz).elim
        · rw [odi_succ hi]
          have h4 : i ∈ k := by
            rcases mem_succ.1 h2 with h5 | rfl
            · exact (isOrd_of_mem_omega hk).1 _ h5 _ (mem_succ.2 (.inr rfl))
            · exact mem_succ.2 (.inr rfl)
          exact mem_succ.2 (.inl (dbl_lt hk i h4))
      · rw [(hQ k hk).1]; exact (tM hk).2.2.2.1
      · rw [hκ', hQl (hlω hk), (hW k hk).1, (hE k hk).1, (hP k hk).1, (hB' k hk).1, (hC k hk).1]; exact h1.ult
      · rw [hκ', hQl (hlω hk), (hE k hk).1, (hP k hk).1, (hB' k hk).1, (hC k hk).1, (hN k hk).1, (hv k hk).1]; exact h1.isUlt
      · rw [(hQ k hk).1, (hW k hk).1, (hE k hk).1, (hP k hk).1, (hB' k hk).1, (hC k hk).1]; exact h1.mem
      · rw [hκ', hQl (hlω hk), (hP k hk).1]; exact h1.mem'
      · rw [(hB' k hk).1]; exact h1.pairB
      · rw [(hN k hk).1, (hQ k hk).2]; exact h1.lvl
      · rw [(hN k hk).1, (hQ k hk).2, (hΔ k hk).1, (hL k hk).1]; exact hL₁ k hk
      · rw [(hΔ k hk).1, (hC k hk).1]; exact (hlk hk).2.1.2.2.2.2.2.2.2
      · rw [(hΔ k hk).1, (hQ k hk).2]; exact fun z hz => (tO (hsω hk)).1.trans _ ((tO (hsω hk)).1.trans _ (tO (hsω hk)).2.1 _ (hDa hk).1.mem) _ hz
      · rw [(hΔ k hk).1]; exact (hDa hk).1.trans
      · rw [(hΔ k hk).1]; exact fun p hp => by obtain ⟨y, z, hy, hz, rfl⟩ := mem_prod.1 hp; exact (hDa hk).1.opair_mem hy hz
      · rw [(hΔ k hk).1]; exact ⟨(hDa hk).1.nat, (hDa hk).1.codes⟩
      · rw [hκ']; exact hPa hk
    · obtain ⟨h1, -⟩ := s2 hk
      have hκ' := (hκ k hk).2
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hΔ'' _ hm, fun _ => ?_⟩
      · rw [hκ']; exact mem_succ.2 (.inl (mem_succ.2 (.inr rfl)))
      · rw [(hQ k hk).2]; exact (tO (hsω hk)).2.2.2.1
      · rw [hκ', (hQ k hk).1, (hW k hk).2, (hE k hk).2, (hP k hk).2, (hB' k hk).2, (hC k hk).2]; exact h1.ult
      · rw [hκ', (hQ k hk).1, (hE k hk).2, (hP k hk).2, (hB' k hk).2, (hC k hk).2, (hN k hk).2, (hv k hk).2]; exact h1.isUlt
      · rw [(hQ k hk).2, (hW k hk).2, (hE k hk).2, (hP k hk).2, (hB' k hk).2, (hC k hk).2]; exact h1.mem
      · rw [hκ', (hQ k hk).1, (hP k hk).2]; exact h1.mem'
      · rw [(hB' k hk).2]; exact h1.pairB
      · rw [(hN k hk).2, ← dbl_succ hk, (hQ _ (hsω hk)).1]; exact h1.lvl
      · rw [(hN k hk).2, ← dbl_succ hk, (hQ _ (hsω hk)).1, (hΔ k hk).2, (hL k hk).2]; exact hL₂ k hk
      · rw [(hΔ k hk).2, (hC k hk).2]; exact (hlk hk).2.2.2.2.2.2.2
      · rw [(hΔ k hk).2, ← dbl_succ hk, (hQ _ (hsω hk)).1]; exact fun z hz => (tM (hsω hk)).1.trans _ ((tM (hsω hk)).1.trans _ (tM (hsω hk)).2.1 _ (hDb hk).1.mem) _ hz
      · rw [(hΔ k hk).2]; exact (hDb hk).1.trans
      · rw [(hΔ k hk).2]; exact fun p hp => by obtain ⟨y, z, hy, hz, rfl⟩ := mem_prod.1 hp; exact (hDb hk).1.opair_mem hy hz
      · rw [(hΔ k hk).2]; exact ⟨(hDb hk).1.nat, (hDb hk).1.codes⟩
      · rw [hκ']; exact hPb hk
  exact hill.false

end Nodes

end

end ZFC

end SetModel
