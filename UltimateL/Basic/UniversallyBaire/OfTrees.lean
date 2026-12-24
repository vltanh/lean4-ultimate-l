module

public import UltimateL.Basic.UniversallyBaire.ExistsTrees

/-!
# The property of Baire from complementing trees

If for every forcing notion of the countable model `V` there are trees that complement the set of reals `A`, then `A` is
universally Baire (`isUB_of_isCompl`). For a space `(X, τ)` and a continuous `f`, force with the nonempty open sets. The generic
real is the common value of `f` on small open sets; a maximal family of disjoint open sets decides which tree has a branch
over it, and at a point `x` outside countably many nowhere dense sets the decided values of the branch form a branch over
`f(x)`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

namespace OpenForcing

variable {X τ f : V}

/-- The nonempty open sets. -/
noncomputable def opP (τ : V) : V := sep τ fun U => ∃ x, x ∈ U

theorem mem_opP {U : V} : U ∈ opP τ ↔ U ∈ τ ∧ ∃ x, x ∈ U := mem_sep

/-- The inclusion order of the nonempty open sets. -/
noncomputable def opR (τ : V) : V := sep (prod (opP τ) (opP τ)) fun z => pfst z ⊆ psnd z

theorem le_op {q p : V} : Le (opP τ) (opR τ) q p ↔ q ∈ opP τ ∧ p ∈ opP τ ∧ q ⊆ p := by
  have h : opair q p ∈ opR τ ↔ opair q p ∈ prod (opP τ) (opP τ) ∧ pfst (opair q p) ⊆ psnd (opair q p) := mem_sep
  rw [Le, h, opair_mem_prod, pfst_opair, psnd_opair]
  tauto

/-- The forcing with the nonempty open sets of a space. -/
noncomputable def opF (hτ : IsTop X τ) (hX : ∃ x, x ∈ X) : ForcingNotion V where
  P := opP τ
  R := opR τ
  isPoset := by
    refine ⟨⟨X, mem_opP.2 ⟨hτ.2.1, hX⟩⟩, fun p hp => le_op.2 ⟨hp, hp, Subset.refl _⟩, fun p q r h1 h2 => ?_⟩
    obtain ⟨h1, -, h3⟩ := le_op.1 h1
    obtain ⟨-, h2, h4⟩ := le_op.1 h2
    exact le_op.2 ⟨h1, h2, fun x hx => h4 x (h3 x hx)⟩

variable {hτ : IsTop X τ} {hX : ∃ x, x ∈ X}

theorem mem_opF {U : V} : U ∈ (opF hτ hX).P ↔ U ∈ τ ∧ ∃ x, x ∈ U := mem_opP

theorem le_opF {q p : V} : Le (opF hτ hX).P (opF hτ hX).R q p ↔ q ∈ (opF hτ hX).P ∧ p ∈ (opF hτ hX).P ∧ q ⊆ p := le_op

theorem mem_of_mem {U x : V} (hτ : IsTop X τ) (hU : U ∈ τ) (hx : x ∈ U) : x ∈ X := hτ.1 U hU x hx

/-- The open sets on which `f` has a constant value at `k`, as a set of pairs. -/
noncomputable def rN (τ f : V) : V := sep (prod (prod omega omega) τ) fun z =>
  ∀ x, x ∈ psnd z → app (app f x) (pfst (pfst z)) = psnd (pfst z)

theorem mem_rN {k m U : V} : opair (opair k m) U ∈ rN τ f ↔ ((k ∈ (omega : V) ∧ m ∈ (omega : V)) ∧ U ∈ τ) ∧
    ∀ x, x ∈ U → app (app f x) k = m := by
  rw [rN, mem_sep, opair_mem_prod, opair_mem_prod]; simp only [pfst_opair, psnd_opair]

/-- The reals with the value `m` at `k` form an open set. -/
theorem exists_const (hf : IsContR X τ f) {U x k : V} (hτ : IsTop X τ) (hU : U ∈ τ) (hx : x ∈ U) (hk : k ∈ (omega : V)) :
    ∃ W, W ∈ τ ∧ x ∈ W ∧ W ⊆ U ∧ ∀ z, z ∈ W → app (app f z) k = app (app f x) k := by
  have hO : ∀ y, y ∈ sep (Rl V) (fun y => app y k = app (app f x) k) ↔ y ∈ Rl V ∧ app y k = app (app f x) k :=
    fun y => mem_sep
  have h1 : IsOpenR (sep (Rl V) fun y => app y k = app (app f x) k) := by
    refine ⟨fun y hy => ((hO y).1 hy).1, fun y hy => ⟨succ k, succ_mem_omega hk, fun z hz h => (hO z).2 ⟨hz, ?_⟩⟩⟩
    obtain ⟨hy, h2⟩ := (hO y).1 hy
    have hk' := mem_omega_subset (succ_mem_omega hk)
    rw [← h2, ← (mem_Rl.1 hz).app_rst hk' (by simp), h, (mem_Rl.1 hy).app_rst hk' (by simp)]
  have hxX := mem_of_mem hτ hU hx
  refine ⟨_, hτ.2.2.1 _ _ hU (hf.2 _ h1), mem_inter.2 ⟨hx, mem_pre.2 ⟨hxX, (hO _).2 ⟨hf.1.app_mem hxX, rfl⟩⟩⟩,
    fun z hz => (mem_inter.1 hz).1, fun z hz => ((hO _).1 (mem_pre.1 (mem_inter.1 hz).2).2).2⟩

variable (G : Generic (opF hτ hX))

/-- The generic real. -/
noncomputable def gR (f : V) : G.Ext := G.sel (rN τ f)

theorem opair_mem_gR {k m : V} : opair (G.chkEmb k) (G.chkEmb m) ∈ gR G f ↔
    ∃ U, U ∈ G ∧ opair (opair k m) U ∈ rN τ f := by
  rw [gR, G.mem_sel]
  constructor
  · rintro ⟨x, U, h1, h2, h3⟩
    rw [← G.chkEmb.map_opair] at h3
    exact ⟨U, h2, G.chkEmb.eq_iff.1 h3 ▸ h1⟩
  · rintro ⟨U, h1, h2⟩
    exact ⟨_, U, h2, h1, (G.chkEmb.map_opair k m).symm⟩

theorem isFunc_gR (hf : IsContR X τ f) : IsFunc (gR G f) omega omega := by
  let i := G.chkEmb
  refine ⟨fun z hz => ?_, fun k hk => ?_⟩
  · obtain ⟨x, U, h1, -, rfl⟩ := G.mem_sel.1 hz
    obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h1).1).1
    change i (opair k m) ∈ _
    rw [i.map_opair]
    exact opair_mem_prod.2 ⟨i.mem_omega_iff.2 hk, i.mem_omega_iff.2 hm⟩
  · obtain ⟨k, hk, rfl⟩ := i.exists_omega hk
    rw [i.mem_omega_iff] at hk
    obtain ⟨U, hU, m, h1⟩ := G.meets' (D := fun U => ∃ m, opair (opair k m) U ∈ rN τ f) (by prove_def) fun Q hQ => by
      obtain ⟨hQτ, x, hx⟩ := mem_opF.1 hQ
      obtain ⟨W, hW, hxW, hWQ, h1⟩ := exists_const hf hτ hQτ hx hk
      exact ⟨W, le_opF.2 ⟨mem_opF.2 ⟨hW, x, hxW⟩, hQ, hWQ⟩, _, mem_rN.2 ⟨⟨⟨hk,
        (mem_Rl.1 (hf.1.app_mem (mem_of_mem hτ hQτ hx))).app_mem hk⟩, hW⟩, h1⟩⟩
    refine ⟨i m, (opair_mem_gR G).2 ⟨U, hU, h1⟩, fun b hb => ?_⟩
    obtain ⟨z, U', h2, hU', h3⟩ := G.mem_sel.1 hb
    obtain ⟨k', m', -, -, rfl⟩ := mem_prod.1 (opair_mem_prod.1 ((mem_sep).1 h2).1).1
    change _ = i (opair k' m') at h3
    rw [i.map_opair, opair_inj, i.eq_iff] at h3
    obtain ⟨rfl, rfl⟩ := h3
    obtain ⟨W, hW, h4, h5⟩ := G.dir hU hU'
    obtain ⟨-, x, hx⟩ := mem_opF.1 (G.mem_P hW)
    rw [← (mem_rN.1 h1).2 x ((le_opF.1 h4).2.2 x hx), (mem_rN.1 h2).2 x ((le_opF.1 h5).2.2 x hx)]

/-- If `f` has constant restrictions to `n` on a set in the generic filter, then this is the restriction of the generic
real. -/
theorem rst_gR (hf : IsContR X τ f) {U n s : V} (hU : U ∈ G) (hn : n ∈ (omega : V))
    (h : ∀ x, x ∈ U → rst (app f x) n = s) : rst (gR G f) (G.chkEmb n) = G.chkEmb s := by
  let i := G.chkEmb
  have hr := isFunc_gR G hf
  have hn' := mem_omega_subset (i.mem_omega_iff.2 hn)
  obtain ⟨hUτ, x₀, hx₀⟩ := mem_opF.1 (G.mem_P hU)
  have hs : IsFunc s n omega := h x₀ hx₀ ▸
    (mem_Rl.1 (hf.1.app_mem (mem_of_mem hτ hUτ hx₀))).rst (mem_omega_subset hn)
  have hs' : IsFunc (i s) (i n) omega := by rw [← i.map_omega]; exact i.isFunc_iff.2 hs
  refine (hr.rst hn').ext hs' fun k hk => ?_
  obtain ⟨k, hk', rfl⟩ := i.mem_map.1 hk
  have hkω := mem_omega_subset hn k hk'
  rw [hr.app_rst hn' hk]
  have h1 := hr.opair_app_mem (i.mem_omega_iff.2 hkω)
  obtain ⟨m, -, hm⟩ := i.exists_omega (hr.app_mem (i.mem_omega_iff.2 hkω))
  rw [hm, opair_mem_gR] at h1
  obtain ⟨W, hW, h2⟩ := h1
  obtain ⟨W', hW', h3, h4⟩ := G.dir hU hW
  obtain ⟨-, x, hx⟩ := mem_opF.1 (G.mem_P hW')
  have hxU := (le_opF.1 h3).2.2 x hx
  rw [hm, ← i.map_app, ← h x hxU, (mem_Rl.1 (hf.1.app_mem (mem_of_mem hτ hUτ hxU))).app_rst (mem_omega_subset hn) hk',
    (mem_rN.1 h2).2 x ((le_opF.1 h4).2.2 x hx)]

/-- On a smaller open set, the restrictions of the values of `f` to `n` are constant. -/
theorem exists_const_rst (hτ : IsTop X τ) (hf : IsContR X τ f) {U x n : V} (hU : U ∈ τ) (hx : x ∈ U)
    (hn : n ∈ (omega : V)) :
    ∃ W, W ∈ τ ∧ x ∈ W ∧ W ⊆ U ∧ ∀ z, z ∈ W → rst (app f z) n = rst (app f x) n := by
  have hO : ∀ y, y ∈ sep (Rl V) (fun y => rst y n = rst (app f x) n) ↔ y ∈ Rl V ∧ rst y n = rst (app f x) n :=
    fun y => mem_sep
  have h1 : IsOpenR (sep (Rl V) fun y => rst y n = rst (app f x) n) :=
    ⟨fun y hy => ((hO y).1 hy).1, fun y hy => ⟨n, hn, fun z hz h => (hO z).2 ⟨hz, h.trans ((hO y).1 hy).2⟩⟩⟩
  have hxX := mem_of_mem hτ hU hx
  refine ⟨_, hτ.2.2.1 _ _ hU (hf.2 _ h1), mem_inter.2 ⟨hx, mem_pre.2 ⟨hxX, (hO _).2 ⟨hf.1.app_mem hxX, rfl⟩⟩⟩,
    fun z hz => (mem_inter.1 hz).1, fun z hz => ((hO _).1 (mem_pre.1 (mem_inter.1 hz).2).2).2⟩

/-- A definable form of "the condition forces that `σ` is a branch over the generic real". -/
theorem exists_forcesBranch (hτ : IsTop X τ) (hX : ∃ x, x ∈ X) (f T α : V) : ∃ F : V → V → Prop,
    (DP fun c : Fin 2 → V => F (c 0) (c 1)) ∧
    (∀ U σ, F U σ → ∀ H : Generic (opF hτ hX), U ∈ H → IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f) (H.val σ)) ∧
    (∀ (H : Generic (opF hτ hX)) (σ : V), IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f) (H.val σ) → ∃ U, U ∈ H ∧ F U σ) ∧
    ∀ U W σ, F U σ → Le (opF hτ hX).P (opF hτ hX).R W U → F W σ := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun _ (c : Fin 4 → _) => IsBranch (c 0) (c 1) (c 2) (c 3) := by prove_up
  let v : V → Fin 4 → V := fun σ => ![chk T, chk α, selN (rN τ f), σ]
  have hv : ∀ (H : Generic (opF hτ hX)) (U σ : V), IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f) (H.val σ) ↔
      ∃ U, U ∈ H ∧ Forces (opF hτ hX).P (opF hτ hX).R χ U (v σ) := fun H _ σ => by
    have h1 := H.realize_iff χ (v σ)
    rw [show (fun j => H.val (v σ j)) = ![H.chkEmb T, H.chkEmb α, gR H f, H.val σ] from by
      funext j; fin_cases j <;> rfl] at h1
    exact (hχ ⟨H.Ext⟩ ![H.chkEmb T, H.chkEmb α, gR H f, H.val σ]).trans h1
  refine ⟨fun U σ => Forces (opF hτ hX).P (opF hτ hX).R χ U (v σ), ?_, fun U σ h H hH => (hv H U σ).2 ⟨U, hH, h⟩,
    fun H σ h => (hv H ∅ σ).1 h, fun U W σ h hW => h.mono (opF hτ hX).isPoset hW⟩
  refine (DP.forces χ (v := ![fun _ => chk T, fun _ => chk α, fun _ => selN (rN τ f), fun c => c 1]) (.const _) (.const _)
    (.var 0) ?_).congr fun c => iff_of_eq (congrArg (Forces (opF hτ hX).P (opF hτ hX).R χ (c 0)) ?_)
  · intro i; fin_cases i
    · exact .const _
    · exact .const _
    · exact .const _
    · exact .var 1
  · ext i; fin_cases i <;> rfl

/-- A definable form of "the condition forces that `t` is the restriction of `σ` to `n`". -/
theorem exists_forcesRst (ℙ : ForcingNotion V) : ∃ F : V → V → V → V → Prop,
    (DP fun c : Fin 4 → V => F (c 0) (c 1) (c 2) (c 3)) ∧
    (∀ W σ n t, F W σ n t → ∀ H : Generic ℙ, W ∈ H → rst (H.val σ) (H.chkEmb n) = H.chkEmb t) ∧
    (∀ (H : Generic ℙ) (σ n t : V), rst (H.val σ) (H.chkEmb n) = H.chkEmb t → ∃ W, W ∈ H ∧ F W σ n t) ∧
    ∀ U W σ n t, F U σ n t → Le ℙ.P ℙ.R W U → F W σ n t := by
  obtain ⟨χ, hχ⟩ : UP.{u} fun _ (c : Fin 3 → _) => rst (c 0) (c 1) = c 2 := by prove_up
  let v : V → V → V → Fin 3 → V := fun σ n t => ![σ, chk n, chk t]
  have hv : ∀ (H : Generic ℙ) (σ n t : V), rst (H.val σ) (H.chkEmb n) = H.chkEmb t ↔
      ∃ U, U ∈ H ∧ Forces ℙ.P ℙ.R χ U (v σ n t) := fun H σ n t => by
    have h1 := H.realize_iff χ (v σ n t)
    rw [show (fun j => H.val (v σ n t j)) = ![H.val σ, H.chkEmb n, H.chkEmb t] from by
      funext j; fin_cases j <;> rfl] at h1
    exact (hχ ⟨H.Ext⟩ ![H.val σ, H.chkEmb n, H.chkEmb t]).trans h1
  refine ⟨fun U σ n t => Forces ℙ.P ℙ.R χ U (v σ n t), ?_, fun W σ n t h H hH => (hv H σ n t).2 ⟨W, hH, h⟩,
    fun H σ n t h => (hv H σ n t).1 h, fun U W σ n t h hW => h.mono ℙ.isPoset hW⟩
  refine (DP.forces χ (v := ![fun c : Fin 4 → V => c 1, fun c => chk (c 2), fun c => chk (c 3)]) (.const _) (.const _)
    (.var 0) ?_).congr fun c => iff_of_eq (congrArg (Forces ℙ.P ℙ.R χ (c 0)) ?_)
  · intro i; fin_cases i
    · exact .var 1
    · exact (by prove_def : DT fun c : Fin 4 → V => chk (c 2))
    · exact (by prove_def : DT fun c : Fin 4 → V => chk (c 3))
  · ext i; fin_cases i <;> rfl

end OpenForcing

end ZF

section ZFC

variable [IsZFC V]

open Classical in
/-- A set of nonempty sets has a maximal subset of disjoint sets. -/
theorem exists_max_disjoint (S : V) (hS : ∀ U, U ∈ S → ∃ x, x ∈ U) : ∃ A, A ⊆ S ∧
    (∀ U W x, U ∈ A → W ∈ A → x ∈ U → x ∈ W → U = W) ∧ ∀ U, U ∈ S → ∃ W, W ∈ A ∧ ∃ x, x ∈ U ∧ x ∈ W := by
  obtain ⟨θ, e, hθ, he, hran, -⟩ := exists_ordinal_enum S
  let F : V → V → V := fun ξ h => if ∀ η, η ∈ ξ → app h η = upair ∅ ∅ → ∀ x, x ∈ app e ξ → x ∉ app e η then upair ∅ ∅ else ∅
  have hF : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DT fun k => F (f k) (g k) := fun hf hg => by
    simp only [F]; prove_def
  obtain ⟨c, hcd, h1⟩ : ∃ c : V → V, (∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun k => c (f k)) ∧
      ∀ ξ, c ξ = F ξ (lam ξ c) := ⟨recV F, fun hf => by prove_def, fun ξ => recV_eq ξ⟩
  have hc : ∀ ξ, c ξ = upair ∅ ∅ ↔ ∀ η, η ∈ ξ → c η = upair ∅ ∅ → ∀ x, x ∈ app e ξ → x ∉ app e η := fun ξ => by
    have h2 : (∅ : V) ≠ upair (∅ : V) (∅ : V) := fun h => by
      have h' : (∅ : V) ∈ upair (∅ : V) ∅ := by simp
      rw [← h] at h'
      exact notMem_empty _ h'
    have h3 : (∀ η, η ∈ ξ → app (lam ξ c) η = upair ∅ ∅ → ∀ x, x ∈ app e ξ → x ∉ app e η) ↔
        ∀ η, η ∈ ξ → c η = upair ∅ ∅ → ∀ x, x ∈ app e ξ → x ∉ app e η :=
      forall_congr' fun η => forall_congr' fun hη => by
        rw [show app (lam ξ c) η = c η from app_lam hη (by prove_def)]
    rw [h1, ← h3]
    simp only [F]
    split
    · exact iff_of_true rfl ‹_›
    · exact iff_of_false (fun h => h2 h) ‹_›
  have hA : ∀ U, U ∈ repl (sep θ fun ξ => c ξ = upair ∅ ∅) (app e) ↔ ∃ ξ, (ξ ∈ θ ∧ c ξ = upair ∅ ∅) ∧ U = app e ξ :=
    fun U => (mem_repl).trans (exists_congr fun ξ => and_congr_left fun _ => mem_sep)
  have heS : ∀ ξ, ξ ∈ θ → app e ξ ∈ S := fun ξ hξ => hran ▸ he.app_mem hξ
  refine ⟨repl (sep θ fun ξ => c ξ = upair ∅ ∅) (app e), fun U hU => ?_, fun U W x hU hW hxU hxW => ?_, fun U hU => ?_⟩
  · obtain ⟨ξ, ⟨hξ, -⟩, rfl⟩ := (hA U).1 hU
    exact heS ξ hξ
  · obtain ⟨ξ, ⟨hξ, h1⟩, rfl⟩ := (hA U).1 hU
    obtain ⟨η, ⟨hη, h2⟩, rfl⟩ := (hA W).1 hW
    rcases (hθ.mem hξ).trichotomy (hθ.mem hη) with h | rfl | h
    · exact ((hc η).1 h2 ξ h h1 x hxW hxU).elim
    · rfl
    · exact ((hc ξ).1 h1 η h h2 x hxU hxW).elim
  · obtain ⟨ξ, h1⟩ := mem_ran.1 (hran ▸ hU)
    obtain ⟨ξ', hξ, h2⟩ := he.mem_iff.1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h2
    by_cases h : c ξ = upair ∅ ∅
    · obtain ⟨x, hx⟩ := hS _ hU
      exact ⟨_, (hA _).2 ⟨ξ, ⟨hξ, h⟩, rfl⟩, x, hx, hx⟩
    · rw [hc] at h
      push Not at h
      obtain ⟨η, hη, h3, x, hx, hx'⟩ := h
      exact ⟨_, (hA _).2 ⟨η, ⟨hθ.trans hη hξ, h3⟩, rfl⟩, x, hx, hx'⟩

namespace OpenForcing

variable {X τ f : V}

variable {hτ : IsTop X τ} {hX : ∃ x, x ∈ X}

variable (G : Generic (opF hτ hX))

/-- If near `x` the open sets decide all finite restrictions of a branch over the generic real, then the decided values form a
branch over `f(x)`. -/
theorem mem_proj_of_decided [Countable V] (hf : IsContR X τ f) {T α σ x U : V} (hU : U ∈ τ)
    (hB : ∀ H : Generic (opF hτ hX), U ∈ H → IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f) (H.val σ)) (hxX : x ∈ X)
    {D : V → V → V → Prop} (hDd : DP fun c : Fin 3 → V => D (c 0) (c 1) (c 2))
    (hD : ∀ W n t, D W n t → ∀ H : Generic (opF hτ hX), W ∈ H → rst (H.val σ) (H.chkEmb n) = H.chkEmb t)
    (h : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ x ∈ W) ∧ W ⊆ U ∧ (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧ ∃ t, D W n t) :
    app f x ∈ proj T α := by
  have hDd' : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => D (f c) (g c) (h c) :=
    fun hf hg hh => hDd.subst (t := ![_, _, _]) fun i => by fin_cases i <;> assumption
  obtain ⟨t, -, ht⟩ := exists_fn (R := fun n t => ∃ W, (W ∈ τ ∧ x ∈ W) ∧ W ⊆ U ∧
    (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧ D W n t) omega fun n hn => by
      obtain ⟨W, h1, h2, h3, t, h4⟩ := h n hn; exact ⟨t, W, h1, h2, h3, h4⟩
  have hfx := mem_Rl.1 (hf.1.app_mem hxX)
  -- two stages are decided in a common generic extension
  have key : ∀ m n, m ∈ (omega : V) → n ∈ (omega : V) → ∃ H : Generic (opF hτ hX), U ∈ H ∧
      rst (H.val σ) (H.chkEmb m) = H.chkEmb (app t m) ∧ rst (H.val σ) (H.chkEmb n) = H.chkEmb (app t n) ∧
      rst (gR H f) (H.chkEmb n) = H.chkEmb (rst (app f x) n) := fun m n hm hn => by
    obtain ⟨W, ⟨hW, hxW⟩, hWU, -, h1⟩ := ht m hm
    obtain ⟨W', ⟨hW', hxW'⟩, -, h2, h3⟩ := ht n hn
    have hP : ∀ {Z}, Z ∈ τ → x ∈ Z → Z ∈ (opF hτ hX).P := fun hZ hxZ => mem_opF.2 ⟨hZ, x, hxZ⟩
    have hI := hP (hτ.2.2.1 _ _ hW hW') (mem_inter.2 ⟨hxW, hxW'⟩)
    obtain ⟨H, hH⟩ := exists_generic (opF hτ hX) hI
    have hHW := H.up hH (le_opF.2 ⟨hI, hP hW hxW, fun z hz => (mem_inter.1 hz).1⟩)
    have hHW' := H.up hH (le_opF.2 ⟨hI, hP hW' hxW', fun z hz => (mem_inter.1 hz).2⟩)
    exact ⟨H, H.up hHW (le_opF.2 ⟨hP hW hxW, hP hU (hWU x hxW), hWU⟩), hD _ _ _ h1 H hHW, hD _ _ _ h3 H hHW', rst_gR H hf hHW' hn h2⟩
  have hsub : ∀ {n}, n ∈ (omega : V) → ∀ H : Generic (opF hτ hX), H.chkEmb n ⊆ omega := fun hn H =>
    mem_omega_subset (H.chkEmb.mem_omega_iff.2 hn)
  have hval : ∀ n, n ∈ (omega : V) → IsFunc (app t n) n α := fun n hn => by
    obtain ⟨H, hUH, -, h1, -⟩ := key n n hn hn
    have h2 := (hB H hUH).1.rst (hsub hn H)
    rw [h1] at h2
    exact H.chkEmb.isFunc_iff.1 h2
  have happ : ∀ n k, n ∈ (omega : V) → k ∈ n → app (app t n) k = app (app t (succ k)) k := fun n k hn hk => by
    have hk' := succ_mem_omega (mem_omega_subset hn k hk)
    obtain ⟨H, hUH, h1, h2, -⟩ := key n (succ k) hn hk'
    refine H.chkEmb.eq_iff.1 ?_
    rw [H.chkEmb.map_app (app t n), H.chkEmb.map_app (app t (succ k)), ← h1, ← h2, (hB H hUH).1.app_rst (hsub hn H) (H.chkEmb.mem_iff.2 hk),
      (hB H hUH).1.app_rst (hsub hk' H) (H.chkEmb.mem_iff.2 (by simp))]
  let y : V := lam omega fun k => app (app t (succ k)) k
  have hy : ∀ k, k ∈ (omega : V) → app y k = app (app t (succ k)) k := fun k hk => app_lam hk
  have hyf : IsFunc y omega α := (isFn_lam _).isFunc fun k hk => by
    rw [show app (lam omega fun k => app (app t (succ k)) k) k = _ from hy k hk]
    exact (hval _ (succ_mem_omega hk)).app_mem (by simp)
  refine mem_proj.2 ⟨hfx, y, hyf, fun n hn => ?_⟩
  have h1 : rst y n = app t n := (hyf.rst (mem_omega_subset hn)).ext (hval n hn) fun k hk => by
    rw [hyf.app_rst (mem_omega_subset hn) hk, hy k (mem_omega_subset hn k hk), happ n k hn hk]
  obtain ⟨H, hUH, -, h2, h3⟩ := key n n hn hn
  have h4 := (hB H hUH).2 _ (H.chkEmb.mem_omega_iff.2 hn)
  rw [h2, h3, ← H.chkEmb.map_opair, H.chkEmb.mem_iff] at h4
  rwa [h1]

end OpenForcing

open OpenForcing in
/-- If there are complementing trees for every forcing notion, then the set of reals is universally Baire. -/
theorem isUB_of_isCompl [Countable V] {A : V} (hA : A ⊆ Rl V)
    (h : ∀ ℙ : ForcingNotion V, ∃ T₀ T₁ α, IsCompl ℙ A T₀ T₁ α) : IsUB A := by
  refine ⟨hA, fun X τ f hτ hf => ?_⟩
  by_cases hX : ∃ x, x ∈ X
  swap
  · exact ⟨X, hτ.2.1, lam omega fun _ => ∅, isFn_lam _, fun k hk => by
      rw [show app (lam omega fun _ => (∅ : V)) k = ∅ from app_lam hk]
      exact fun U hU hU' => ⟨U, hU, hU', Subset.refl _, fun x _ => notMem_empty x⟩, fun x hx => (hX ⟨x, hx⟩).elim⟩
  let ℙ := opF hτ hX
  obtain ⟨T₀, T₁, α, hT⟩ := h ℙ
  obtain ⟨F₀, hF₀, hF₀a, hF₀b, hF₀c⟩ := exists_forcesBranch hτ hX f T₀ α
  obtain ⟨F₁, hF₁, hF₁a, hF₁b, hF₁c⟩ := exists_forcesBranch hτ hX f T₁ α
  obtain ⟨D, hD, hDa, hDb, hDc⟩ := exists_forcesRst ℙ
  have hF₀' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₀ (f c) (g c) := fun hf hg => DP.comp₂ hF₀ hf hg
  have hF₁' : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => F₁ (f c) (g c) := fun hf hg => DP.comp₂ hF₁ hf hg
  have hD' : ∀ {n : ℕ} {f g h k : (Fin n → V) → V}, DT f → DT g → DT h → DT k → DP fun c => D (f c) (g c) (h c) (k c) :=
    fun hf hg hh hk => hD.subst (t := ![_, _, _, _]) fun i => by fin_cases i <;> assumption
  -- a maximal disjoint family of open sets that decide the tree
  let S : V := sep ℙ.P fun U => ∃ σ, F₀ U σ ∨ F₁ U σ
  have hS : ∀ U, U ∈ S ↔ U ∈ ℙ.P ∧ ∃ σ, F₀ U σ ∨ F₁ U σ := fun U => mem_sep
  have hSd : ∀ W, W ∈ ℙ.P → ∃ U, Le ℙ.P ℙ.R U W ∧ U ∈ S := fun W hW => by
    obtain ⟨H, hH⟩ := exists_generic ℙ hW
    have h1 : gR H f ∈ proj (H.chkEmb T₀) (H.chkEmb α) ∨ gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α) := by
      by_cases h : gR H f ∈ proj (H.chkEmb T₁) (H.chkEmb α)
      · exact .inr h
      · exact .inl (hT.generic H ▸ mem_sdiff.2 ⟨mem_Rl.2 (isFunc_gR H hf), h⟩)
    obtain ⟨σ, U, hU, h2⟩ : ∃ σ U, U ∈ H ∧ (F₀ U σ ∨ F₁ U σ) := by
      rcases h1 with h1 | h1
      · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
        obtain ⟨σ, rfl⟩ := H.val_surjective y
        obtain ⟨U, hU, h2⟩ := hF₀b H σ hy
        exact ⟨σ, U, hU, .inl h2⟩
      · obtain ⟨-, y, hy⟩ := mem_proj.1 h1
        obtain ⟨σ, rfl⟩ := H.val_surjective y
        obtain ⟨U, hU, h2⟩ := hF₁b H σ hy
        exact ⟨σ, U, hU, .inr h2⟩
    obtain ⟨Z, -, h3, h4⟩ := H.dir hH hU
    exact ⟨Z, h3, (hS _).2 ⟨h3.1, σ, h2.imp (hF₀c _ _ _ · h4) (hF₁c _ _ _ · h4)⟩⟩
  obtain ⟨M, hMS, hMd, hMm⟩ := exists_max_disjoint S fun U hU => (mem_opF.1 ((hS U).1 hU).1).2
  have hMP : ∀ U, U ∈ M → U ∈ τ ∧ ∃ x, x ∈ U := fun U hU => mem_opF.1 ((hS U).1 (hMS U hU)).1
  obtain ⟨g, -, hg⟩ := exists_fn (R := fun U σ => F₀ U σ ∨ F₁ U σ) M fun U hU => ((hS U).1 (hMS U hU)).2
  -- the open sets that decide the restriction to `n`
  let E : V → V → V → Prop := fun n W U => W ⊆ U ∧ (∃ s, ∀ z, z ∈ W → rst (app f z) n = s) ∧ ∃ t, D W (app g U) n t
  have hE : ∀ {n : ℕ} {f g h : (Fin n → V) → V}, DT f → DT g → DT h → DP fun c => E (f c) (g c) (h c) := fun h1 h2 h3 => by
    simp only [E]; prove_def
  let O : V → V := fun n => sUnion (sep τ fun W => ∃ U, U ∈ M ∧ E n W U)
  have hO : ∀ n x, x ∈ O n ↔ ∃ W, (W ∈ τ ∧ ∃ U, U ∈ M ∧ E n W U) ∧ x ∈ W := fun n x => by
    simp only [O]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  have hOd : ∀ {n : ℕ} {f : (Fin n → V) → V}, DT f → DT fun c => O (f c) := fun h1 => by simp only [O]; prove_def
  let N : V := lam omega fun n => X \ O n
  have hN : ∀ n, n ∈ (omega : V) → app N n = X \ O n := fun n hn => app_lam hn
  let Q : V := sUnion (sep M fun U => F₀ U (app g U))
  have hQ : ∀ x, x ∈ Q ↔ ∃ U, (U ∈ M ∧ F₀ U (app g U)) ∧ x ∈ U := fun x => by
    simp only [Q]; rw [mem_sUnion]; exact exists_congr fun W => and_congr_left fun _ => mem_sep
  refine ⟨Q, hτ.2.2.2 _ fun U hU => (hMP U ((mem_sep).1 hU).1).1, N, isFn_lam _, fun n hn W hW ⟨x, hx⟩ => ?_, fun x hx hxN => ?_⟩
  · -- the complement of `O n` is nowhere dense
    have hWP : W ∈ ℙ.P := mem_opF.2 ⟨hW, x, hx⟩
    obtain ⟨U', hU', hU'S⟩ := hSd W hWP
    obtain ⟨U, hU, x₁, hx₁, hx₁'⟩ := hMm U' hU'S
    have hI : U' ∩ U ∈ τ := hτ.2.2.1 _ _ (mem_opF.1 hU'.1).1 (hMP U hU).1
    obtain ⟨Z, hZ, hxZ, hZI, hZc⟩ := exists_const_rst hτ hf hI (mem_inter.2 ⟨hx₁, hx₁'⟩) hn
    have hZP : Z ∈ ℙ.P := mem_opF.2 ⟨hZ, x₁, hxZ⟩
    obtain ⟨H, hH⟩ := exists_generic ℙ hZP
    have hZU : Le ℙ.P ℙ.R Z U := le_opF.2 ⟨hZP, mem_opF.2 (hMP U hU), fun z hz => (mem_inter.1 (hZI z hz)).2⟩
    have hUH : U ∈ H := H.up hH hZU
    have hn' := H.chkEmb.mem_omega_iff.2 hn
    have h1 : IsFunc (H.val (app g U)) omega (H.chkEmb α) := (hg U hU).elim (fun h => (hF₀a _ _ h H hUH).1)
      fun h => (hF₁a _ _ h H hUH).1
    obtain ⟨t, -, ht⟩ := H.chkEmb.exists_fin_func hn (h1.rst (mem_omega_subset hn'))
    obtain ⟨Z₁, hZ₁, h2⟩ := hDb H _ _ _ ht
    obtain ⟨Z₂, -, h3, h4⟩ := H.dir hH hZ₁
    obtain ⟨h5, x₂, hx₂⟩ := mem_opF.1 h3.1
    have h6 : Z₂ ⊆ Z := (le_opF.1 h3).2.2
    refine ⟨Z₂, h5, ⟨x₂, hx₂⟩, fun z hz => (le_opF.1 hU').2.2 z (mem_inter.1 (hZI z (h6 z hz))).1, fun z hz hz' => ?_⟩
    rw [hN n hn, mem_sdiff] at hz'
    exact hz'.2 ((hO _ _).2 ⟨Z₂, ⟨h5, U, hU, fun z hz => (mem_inter.1 (hZI z (h6 z hz))).2,
      ⟨_, fun z hz => hZc z (h6 z hz)⟩, t, hDc _ _ _ _ _ h2 h4⟩, hz⟩)
  · -- outside these sets, membership in `A` is membership in `Q`
    have h1 : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ ∃ U, U ∈ M ∧ E n W U) ∧ x ∈ W := fun n hn => by
      by_contra h
      exact hxN n hn (by rw [hN n hn]; exact mem_sdiff.2 ⟨hx, fun h' => h ((hO _ _).1 h')⟩)
    obtain ⟨W₀, ⟨-, U, hU, hWU, -⟩, hxW₀⟩ := h1 ∅ empty_mem_omega
    have hxU := hWU x hxW₀
    have h2 : ∀ n, n ∈ (omega : V) → ∃ W, (W ∈ τ ∧ x ∈ W) ∧ W ⊆ U ∧ (∀ z, z ∈ W → rst (app f z) n = rst (app f x) n) ∧
        ∃ t, D W (app g U) n t := fun n hn => by
      obtain ⟨W, ⟨hW, U₁, hU₁, h2, ⟨s, h3⟩, h4⟩, hxW⟩ := h1 n hn
      obtain rfl := hMd U₁ U x hU₁ hU (h2 x hxW) hxU
      exact ⟨W, ⟨hW, hxW⟩, h2, fun z hz => (h3 z hz).trans (h3 x hxW).symm, h4⟩
    have hUτ := (hMP U hU).1
    have h3 : ∀ {T}, IsTreeOn T α → (∀ H : Generic ℙ, U ∈ H → IsBranch (H.chkEmb T) (H.chkEmb α) (gR H f)
        (H.val (app g U))) → app f x ∈ proj T α := fun hT' hB =>
      mem_proj_of_decided hf hUτ hB hx (D := fun W n t => D W (app g U) n t) (by prove_def)
        (fun W n t h H hH => hDa _ _ _ _ h H hH) h2
    have h4 : F₀ U (app g U) → app f x ∈ A := fun h => hT.proj₀ ▸ h3 hT.tree₀ (hF₀a _ _ h)
    rw [mem_pre, and_iff_right hx, hQ]
    refine ⟨fun h5 => ⟨U, ⟨hU, (hg U hU).resolve_right fun h6 => ?_⟩, hxU⟩, fun ⟨U₁, ⟨hU₁, h5⟩, hxU₁⟩ => ?_⟩
    · have h7 := h3 hT.tree₁ (hF₁a _ _ h6)
      rw [hT.proj₁] at h7
      exact (mem_sdiff.1 h7).2 h5
    · obtain rfl := hMd U₁ U x hU₁ hU hxU₁ hxU
      exact h4 h5

/-- **Theorem 3.2** (`thm:FMW`; Feng, Magidor and Woodin). A set of reals `A` is universally Baire if and only if for every
forcing notion there are trees `T₀` and `T₁` with `A = p[T₀]` and `ℝ \ A = p[T₁]` such that `p[T₀] = ℝ \ p[T₁]` in every generic
extension. The second clause of the printed theorem does not say what the trees satisfy in the extension; this is the statement that the proof of
Lemma 3.3 uses.

The paper cites this theorem. The argument here is the project's own: the trees search for a real together with a name for it and a descending sequence of conditions that
decides it (`IsUB.exists_isCompl`), and the converse takes the trees for the forcing notion of the open sets of a space (`isUB_of_isCompl`). -/
theorem isUB_iff_isCompl [Countable V] {A : V} (hA : A ⊆ Rl V) :
    IsUB A ↔ ∀ ℙ : ForcingNotion V, ∃ T₀ T₁ α, IsCompl ℙ A T₀ T₁ α :=
  ⟨fun h ℙ => h.exists_isCompl ℙ, isUB_of_isCompl hA⟩

end ZFC

end SetModel
