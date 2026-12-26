module

public import UltimateL.Basic.Reflection.HullStatement

/-!
# The level of the hierarchy over the hull

The hull theorem is reduced to its statement for one pair of hulls (`hullStatement_of_core`).

Suppose that in a symmetric extension of `V_μ` by `Col(ω, <l)` a level of the hierarchy over the trees and the reals satisfies `Ctr`. A condition `q` forces this, and this is a property of `q`
and of the trees that is given by one formula (`SymF`). So the condition also forces it over the collapse of the first submodel `X` of a hull pair, and `X` can be chosen such that its trace is missed by
the tree `T`. The filters of the hull pair form a chain, and there is a generic filter `H` for the collapse of `X` that contains `q`, such that the reals of the symmetric extension are the reals of the
collapse of `Y` (`HullPair.exists_filter`). The level in this extension is a transitive model of `Ctr` in the outer model (`HullPair.exists_level`).

* `SymF.symCtr`, `exists_symF`: `SymF e ψ q κ T κ' S x₀ l γ` says that the condition `q` of `Col(ω, <l)` forces `SymCtr`.
* `HullPair.exists_filter`: the generic filter on `Col(ω, <l)` for the collapse of `X`.
* `HullPair.exists_level`: the model of `Ctr`.
* `hullStatement_of_core`: `HullCore` implies `HullStatement`.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### The forcing statement -/

/-- One formula defines `SymCtr` for the reals of the symmetric extension, from the parameters, the set of names and the filter. -/
theorem UP.symCtr_symR (e : Fin 5 → ℕ) (ψ : RF 1) :
    UP.{u} fun _ (c : Fin 9 → _) => SymCtr e ψ (c 0) (c 1) (c 2) (c 3) (c 4) (symR (c 5) (c 6) (c 7)) (c 8) := by prove_up

/-- A formula for `SymCtr` and the reals of the symmetric extension. -/
noncomputable def scF (e : Fin 5 → ℕ) (ψ : RF 1) : L.BoundedFormula Empty 9 := (UP.symCtr_symR.{u} e ψ).choose

/-- The names of the parameters in `scF`. -/
noncomputable def scV {V : Type u} [L.Structure V] [IsZF V] (κ T κ' S x₀ l γ : V) : Fin 9 → V :=
  ![chk κ, chk T, chk κ', chk S, chk x₀, chk l, chk (symD l), genN (colP l), chk γ]

/-- The condition `q` of `Col(ω, <l)` forces that the level `γ` of the hierarchy over the trees and the reals of the symmetric extension satisfies `Ctr`. -/
def SymF {V : Type u} [L.Structure V] [IsZF V] (e : Fin 5 → ℕ) (ψ : RF 1) (q κ T κ' S x₀ l γ : V) : Prop :=
  Forces (colP l) (colR l) (scF.{u} e ψ) q (scV κ T κ' S x₀ l γ)

theorem UP.symF (e : Fin 5 → ℕ) (ψ : RF 1) : UP.{u} fun _ (c : Fin 8 → _) => SymF e ψ (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) := by
  refine (UP.forces (scF.{u} e ψ) (m := 8) (f := fun _ c => colP (c 6)) (g := fun _ c => colR (c 6)) (h := fun _ c => c 0)
    (v := ![fun _ c => chk (c 1), fun _ c => chk (c 2), fun _ c => chk (c 3), fun _ c => chk (c 4), fun _ c => chk (c 5), fun _ c => chk (c 6), fun _ c => chk (symD (c 6)),
      fun _ c => genN (colP (c 6)), fun _ c => chk (c 7)]) (by prove_up) (by prove_up) (by prove_up) fun i => ?_).congr
    fun A c => iff_of_eq (congrArg (Forces (colP (c 6)) (colR (c 6)) (scF.{u} e ψ) (c 0)) ?_)
  · fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]; prove_up)
  · ext i; fin_cases i <;> rfl

section SymF

variable {V : Type u} [L.Structure V] [IsZF V] {e : Fin 5 → ℕ} {ψ : RF 1} {q κ T κ' S x₀ l γ : V}

theorem realize_scF (H : Generic (levyCol l)) : (scF.{u} e ψ).Realize Empty.elim (fun i => H.val (scV κ T κ' S x₀ l γ i)) ↔
    SymCtr e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀) (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) (H.chkEmb γ) :=
  ((UP.symCtr_symR.{u} e ψ).choose_spec ⟨H.Ext⟩ _).symm

/-- A condition as in `SymF` belongs to the generic filter if the level of the extension satisfies `Ctr`. -/
theorem exists_symF (H : Generic (levyCol l))
    (h : SymCtr e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀) (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) (H.chkEmb γ)) :
    ∃ q, SymF e ψ q κ T κ' S x₀ l γ :=
  let ⟨q, _, h1⟩ := (H.realize_iff _ _).1 ((realize_scF H).2 h); ⟨q, h1⟩

theorem SymF.symCtr (h : SymF e ψ q κ T κ' S x₀ l γ) (H : Generic (levyCol l)) (hq : q ∈ H) :
    SymCtr e ψ (H.chkEmb κ) (H.chkEmb T) (H.chkEmb κ') (H.chkEmb S) (H.chkEmb x₀) (symR (H.chkEmb l) (H.chkEmb (symD l)) H.gen) (H.chkEmb γ) :=
  (realize_scF H).1 ((H.realize_iff _ _).2 ⟨q, hq, h⟩)

end SymF

/-! ### The level over a hull pair -/

/-- The generic filter as a set of its extension. -/
theorem Generic.isImg_gen {V : Type u} [L.Structure V] [IsZF V] {ℙ : ForcingNotion V} (G : Generic ℙ) : IsImg G.chkEmb G G.gen := fun _ => G.mem_gen

namespace HullPair

section Hull

variable {A N : Type u} [L.Structure A] [L.Structure N] [IsZFC A] [IsZFC N] {i : EndEmb A N} {δ l : A} (P : HullPair i δ l)

/-- The collapses of the elements of `X` are countable sets. -/
theorem ctbl_cX (z : P.X) : P.cX z ≼ᶜ omega := by
  have h : i (z : A) ∩ P.x ≼ᶜ omega := (leC_of_subset fun z hz => (mem_inter.1 hz).2).trans P.ctbl_x
  rw [cX_apply, col_eq]
  exact (repl_leC_of_leC_ord isOrd_omega h).trans h

/-- **The generic filter for the collapse of `X`.** The reals of the symmetric extension of the collapse of `X` are the reals of the collapse of `Y`. -/
theorem exists_filter [Countable A] (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {q : P.X} (hq : q ∈ colP P.lX) :
    ∃ (H : Generic (levyCol P.lX)) (E : EndEmb H.Ext N), q ∈ H ∧ (∀ a, E (H.chkEmb a) = P.cX a) ∧
      ∀ y, y ∈ Rl N → (y ∈ E (symR (H.chkEmb P.lX) (H.chkEmb (symD P.lX)) H.gen) ↔ ∃ r : P.Y, y = P.cY r) := by
  have : Countable P.X := Subtype.countable
  have hlim := P.isLim_lX
  have hω : omega ∈ P.lX := (UP.map_iff (P := fun _ c => omega ∈ c 0) (by prove_up) (Sub.inc P.X) ![P.lX]).1 P.omega_mem_l
  have hsX : ∀ α, α ∈ P.lX → SizeLt (Vs α) P.lX :=
    (UP.map_iff (P := fun _ c => ∀ α, α ∈ c 0 → SizeLt (Vs α) (c 0)) (by unfold SizeLt; prove_up) (Sub.inc P.X) ![P.lX]).1 hs
  obtain ⟨H, S, hS, hqH, h1⟩ := (P.isChain hinc).exists_collapse hlim hω hsX (P.ctbl_cX _) hq
  have hS' : IsImg P.cX H S := hS
  refine ⟨H, hS'.emb, hqH, hS'.emb_chk, fun y hy => ?_⟩
  have h2 : (∃ n a, n ∈ (omega : N) ∧ y = ev (app P.g n) (P.cX a)) ↔ ∃ α, α ∈ P.lX ∧ ∃ a, y = ev (S ∩ P.cX (colP α)) (P.cX a) := by
    rw [← h1 y]; exact exists_congr fun n => exists_and_left
  rw [← P.real_iff hinc hy, h2]
  constructor
  · intro h3
    obtain ⟨y, h4, rfl⟩ := hS'.emb.mem_map.1 h3
    obtain ⟨-, α, hα, a, rfl⟩ := (H.isImg_gen.mem_symR hlim.1).1 h4
    exact ⟨α, hα, a, by rw [hS'.emb.map_ev, hS'.emb.map_inter, hS'.emb_gen, hS'.emb_chk, hS'.emb_chk]⟩
  · rintro ⟨α, hα, a, h2⟩
    have h3 : y = hS'.emb (ev (H.gen ∩ H.chkEmb (colP α)) (H.chkEmb a)) := by rw [hS'.emb.map_ev, hS'.emb.map_inter, hS'.emb_gen, hS'.emb_chk, hS'.emb_chk]; exact h2
    rw [h3, hS'.emb.mem_iff]
    exact (H.isImg_gen.mem_symR hlim.1).2 ⟨hS'.emb.mem_Rl_iff.1 (h3 ▸ hy), α, hα, a, rfl⟩

/-- **The model of `Ctr`.** If a condition forces `SymCtr` over the collapse of `X`, then there is a transitive model of `Ctr` with the reals of the collapse of `Y`, whose ordinals belong to this
collapse. -/
theorem exists_level [Countable A] (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) (hs : ∀ α, α ∈ l → SizeLt (Vs α) l) {e : Fin 5 → ℕ} {ψ : RF 1} {q κ T κ' S x₀ γ : P.X}
    (h : SymF e ψ q κ T κ' S x₀ P.lX γ) :
    ∃ (Q : Type u) (_ : L.Structure Q) (_ : IsZF Q) (f : EndEmb Q N) (κ₁ T₁ κ₁' S₁ x₁ : Q), Ctr e ψ κ₁ T₁ κ₁' S₁ x₁ ∧ f κ₁ = P.cX κ ∧ f T₁ = P.cX T ∧ f κ₁' = P.cX κ' ∧ f S₁ = P.cX S ∧
      f x₁ = P.cX x₀ ∧ (∀ y, y ∈ Rl N → ((∃ r, y = f r) ↔ ∃ r : P.Y, y = P.cY r)) ∧ ∀ α : Q, IsOrd α → ∃ β : P.Y, P.cY β = f α := by
  obtain ⟨H, E, hq, hE, h1⟩ := P.exists_filter hinc hs h.mem
  have h2 := E.symCtr_iff.2 (h.symCtr H hq)
  simp only [hE] at h2
  obtain ⟨Q, _, _, f, κ₁, T₁, κ₁', S₁, x₁, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h2.exists_model
  refine ⟨Q, inferInstance, inferInstance, f, κ₁, T₁, κ₁', S₁, x₁, h3, h4, h5, h6, h7, h8, fun y hy => (h9 y hy).trans (h1 y hy), fun α hα => ?_⟩
  obtain ⟨α', -, h11⟩ := P.cX.mem_map.1 (h10 α hα)
  obtain ⟨β, -, h12⟩ := P.exists_ord_eq (α := α') (P.cX.isOrd_iff.1 (h11 ▸ f.isOrd_iff.2 hα))
  exact ⟨β, h12.symm.trans h11.symm⟩

end Hull

end HullPair

/-! ### The reduction -/

/-- **The hull theorem follows from its statement for one pair of hulls.** -/
theorem hullStatement_of_core (h : HullCore.{u}) : HullStatement.{u} := by
  intro N _ _ _ μ hμ _ e ψ δ l κ T κ' S x₀ ρ γ hδ hinc hsup hyp H hc
  obtain ⟨q, hq⟩ := exists_symF H hc
  have hμl := hμ.isLim
  have hTr := isTrans_Vs hμl.1
  have : IsZFC (setSub (Vs μ)) := hμ.isZFC_Vs
  have : Countable (setSub (Vs μ)) := inferInstanceAs (Countable {x // x ∈ setSub (Vs μ)})
  let i := setEmb hTr
  have hi : i.Full := full_setEmb_Vs hμl
  have hlim : ∀ n, n ∈ (omega : N) → IsLim (app (δ : N) n) := fun n hn => (hδ n hn).1.1.1
  -- drop the terms below `ρ`
  obtain ⟨n, hn, hρn⟩ := (hsup _).1 (SetModel.coe_mem_coe.2 hyp.mem)
  obtain ⟨δ', h1, h2, h3, h4, h5⟩ := exists_shift hinc (fun n hn => (hlim n hn).1) hsup hn
  obtain ⟨δ', rfl⟩ : ∃ x, i x = δ' := ⟨⟨δ', isTrans_mem_Vs hμl h1.1 (prod_mem_Vs hμl (ord_mem_Vs hμl hμ.smallCard.2.1) l.2)⟩, rfl⟩
  have hinA : ∀ n, n ∈ (omega : setSub (Vs μ)) → app δ' n ∈ app δ' (succ n) := fun n hn => by
    rw [← i.mem_iff, i.map_app, i.map_app, i.map_succ]; exact h4 _ (i.mem_omega_iff.2 hn)
  -- the ordinal `l` is a strong limit
  have hs : ∀ α, α ∈ l → SizeLt (Vs α) l := fun α hα => by
    obtain ⟨n, hn, hαn⟩ := (hsup _).1 (SetModel.coe_mem_coe.2 hα)
    obtain ⟨η, hη, h6⟩ := i.mem_map.1 ((hsup _).2 ⟨_, succ_mem_omega hn, hinc n hn⟩ : app (δ : N) n ∈ i l)
    have h7 : IsInacc η := hi.isInacc_iff.1 (h6 ▸ (hδ n hn).1)
    exact ⟨η, hη, (h7.sizeLt_Vs (i.mem_iff.1 (h6 ▸ hαn))).choose_spec.2.trans (leC_of_subset (h7.1.1.1.1 _ (h7.sizeLt_Vs (i.mem_iff.1 (h6 ▸ hαn))).choose_spec.1))⟩
  -- the missed sets form a condition
  have hρO : IsOrd (succ ρ) := hyp.lim.1.succ
  have hb : ((missP T κ ρ : setSub (Vs μ)) : N) ∈ condQ (app (i δ') ∅) := by
    refine mem_condQ.2 ⟨?_, hi.isStat_iff.2 hyp.stat, (i.forall_mem (P := fun x => x ≼ᶜ omega)).2 fun x hx => ?_⟩
    · rw [h2]
      have h6 : (Vs (succ (ρ : N))) ∈ Vs (app (δ : N) n) := Vs_mem_Vs (hlim n hn) ((hlim n hn).2.2 _ hρn)
      refine isTrans_mem_Vs (hlim n hn) (fun x hx => ?_) (power_mem_Vs (hlim n hn) h6)
      obtain ⟨x, hx', rfl⟩ := i.mem_map.1 (show x ∈ i (missP T κ ρ) from hx)
      rw [mem_power, show Vs (succ (ρ : N)) = i (Vs (succ ρ)) by rw [hi.map_Vs hρO, i.map_succ]; rfl]
      exact i.subset_iff.2 (mem_missP.1 hx').1
    · rw [← i.map_omega]; exact hi.leC_iff.2 (mem_missP.1 hx).2.1
  obtain ⟨P, -, hP, hPb⟩ := exists_hullPair hμ (δ := δ') (l := l) (b := missP T κ ρ) (c₀ := opair (opair (opair κ T) (opair κ' S)) (opair (opair x₀ ρ) (opair γ q)))
    (fun m hm => by obtain ⟨k, hk, h6⟩ := h3 m hm; exact h6 ▸ hδ k hk) h4 h5 hb
  have hfst : ∀ {x}, x ∈ P.X → pfst x ∈ P.X := fun {x} hx => UT.mem_sub (f := fun _ c => pfst (c 0)) (by prove_up) P.X ![x] fun i => by fin_cases i; exact hx
  have hsnd : ∀ {x}, x ∈ P.X → psnd x ∈ P.X := fun {x} hx => UT.mem_sub (f := fun _ c => psnd (c 0)) (by prove_up) P.X ![x] fun i => by fin_cases i; exact hx
  have q1 := hfst (hfst (hfst hP))
  have q2 := hsnd (hfst (hfst hP))
  have q3 := hfst (hsnd (hfst hP))
  have q4 := hsnd (hsnd (hfst hP))
  have q5 := hfst (hfst (hsnd hP))
  have q6 := hsnd (hfst (hsnd hP))
  have q7 := hfst (hsnd (hsnd hP))
  have q8 := hsnd (hsnd (hsnd hP))
  simp only [pfst_opair, psnd_opair] at q1 q2 q3 q4 q5 q6 q7 q8
  rw [hyp.sup] at hPb
  have hypX : HullHyp e P.lX (⟨κ, q1⟩ : P.X) ⟨T, q2⟩ ⟨κ', q3⟩ ⟨S, q4⟩ ⟨x₀, q5⟩ ⟨ρ, q6⟩ :=
    (UP.map_iff (UP.hullHyp e) (Sub.inc P.X) ![P.lX, ⟨κ, q1⟩, ⟨T, q2⟩, ⟨κ', q3⟩, ⟨S, q4⟩, ⟨x₀, q5⟩, ⟨ρ, q6⟩]).1 hyp
  have hqX : SymF e ψ (⟨q, q8⟩ : P.X) ⟨κ, q1⟩ ⟨T, q2⟩ ⟨κ', q3⟩ ⟨S, q4⟩ ⟨x₀, q5⟩ P.lX ⟨γ, q7⟩ :=
    (UP.map_iff (UP.symF e ψ) (Sub.inc P.X) ![⟨q, q8⟩, ⟨κ, q1⟩, ⟨T, q2⟩, ⟨κ', q3⟩, ⟨S, q4⟩, ⟨x₀, q5⟩, P.lX, ⟨γ, q7⟩]).1 hq
  obtain ⟨Q, _, _, f, κ₁, T₁, κ₁', S₁, x₁, r1, r2, r3, r4, r5, r6, r7, r8⟩ := P.exists_level hinA hs hqX
  exact h _ N i δ' l P hinA e ψ _ _ _ _ _ _ hypX hPb Q f κ₁ T₁ κ₁' S₁ x₁ r1 r2 r3 r4 r5 r6 r7 r8

end SetModel
