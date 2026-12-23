module

public import UltimateL.Basic.Forcing.Evaluate
public import UltimateL.Basic.Forcing.Filter
public import UltimateL.Basic.SetTheory.Uniform

/-!
# Two-step iterations

Let `G` be a generic filter on a forcing notion `ℚ` of the countable model `V`, and `𝕊` a forcing notion of `V[G]`. A forcing
notion of `V`, the two-step iteration of `ℚ` and a name of `𝕊` below a condition that forces the name to be a poset, has for each
`V[G]`-generic filter `H` on `𝕊` a `V`-generic filter `K` and an embedding of `V[G][H]` in `V[K]` that fixes the elements of `V`
(`Generic.exists_iteration`).

The conditions are the pairs `⟨q, s⟩` of a condition `q` and a name `s` such that `q` forces `s` to be in the name of the poset.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- A condition forces a formula if and only if the formula is true in all extensions by generic filters that contain the
condition. -/
theorem forces_iff [Countable V] {ℙ : ForcingNotion V} {χ : L.BoundedFormula Empty n} {q : V} {v : Fin n → V} :
    Forces ℙ.P ℙ.R χ q v ↔ q ∈ ℙ.P ∧ ∀ H : Generic ℙ, q ∈ H → χ.Realize Empty.elim fun i => H.val (v i) := by
  refine ⟨fun h => ⟨h.mem, fun H hH => (H.realize_iff χ v).2 ⟨q, hH, h⟩⟩, fun ⟨hq, h⟩ =>
    Forces.of_dense ℙ.isPoset hq fun r hr => ?_⟩
  obtain ⟨H, hH⟩ := exists_generic ℙ hr.1
  obtain ⟨p, hp, h1⟩ := (H.realize_iff χ v).1 (h H (H.up hH hr))
  obtain ⟨s, -, h2, h3⟩ := H.dir hH hp
  exact ⟨s, h2, h1.mono ℙ.isPoset h3⟩

/-- A uniformly definable predicate that is true in a generic extension is true in all extensions by generic filters that
contain a certain condition. -/
theorem UP.exists_forced [Countable V] {ℙ : ForcingNotion V} {Q : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hQ : UP.{u} Q)
    (G : Generic ℙ) (v : Fin n → V) (h : Q ⟨G.Ext⟩ fun i => G.val (v i)) :
    ∃ q, q ∈ G ∧ ∀ H : Generic ℙ, q ∈ H → Q ⟨H.Ext⟩ fun i => H.val (v i) := by
  obtain ⟨χ, hχ⟩ := hQ
  obtain ⟨q, hq, h1⟩ := (G.realize_iff χ v).1 ((hχ ⟨G.Ext⟩ _).1 h)
  exact ⟨q, hq, fun H hH => (hχ ⟨H.Ext⟩ _).2 ((forces_iff.1 h1).2 H hH)⟩

/-- That a condition forces a uniformly definable predicate is definable. -/
theorem UP.forced [Countable V] (ℙ : ForcingNotion V) {Q : ∀ M : ZModel.{u}, (Fin n → M) → Prop} (hQ : UP.{u} Q) :
    DP fun c : Fin (n + 1) → V => c 0 ∈ ℙ.P ∧ ∀ H : Generic ℙ, c 0 ∈ H → Q ⟨H.Ext⟩ fun i => H.val (c i.succ) := by
  obtain ⟨χ, hχ⟩ := hQ
  refine (DP.forces χ (v := fun i c => c i.succ) (.const ℙ.P) (.const ℙ.R) (.var 0) fun i => .var _).congr fun c => ?_
  rw [forces_iff]
  exact and_congr_right fun _ => forall_congr' fun H => imp_congr_right fun _ =>
    hχ ⟨H.Ext⟩ fun i => H.val (c i.succ)

instance [Countable V] {ℙ : ForcingNotion V} (G : Generic ℙ) : Countable G.Ext := G.val_surjective.countable

namespace Iteration

variable [Countable V] {ℚ : ForcingNotion V} {q₀ N A R : V}

/-- The condition `q` forces the name `s` to be in the name `A`. -/
def FP (ℚ : ForcingNotion V) (A q s : V) : Prop := q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → H.val s ∈ H.val A

/-- The condition `q` forces `s ≤ t` for the names `A` and `R` of a poset and its relation. -/
def FR (ℚ : ForcingNotion V) (A R q s t : V) : Prop :=
  q ∈ ℚ.P ∧ ∀ H : Generic ℚ, q ∈ H → Le (H.val A) (H.val R) (H.val s) (H.val t)

@[defn] protected theorem DP.fP {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => FP ℚ A (f c) (g c) :=
  have h : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  (h.forced ℚ).subst (t := ![f, g, fun _ => A]) fun i => by fin_cases i <;> first | assumption | exact .const _

@[defn] protected theorem DP.fR {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => FR ℚ A R (f c) (g c) (h c) :=
  have hL : UP.{u} fun _ (c : Fin 4 → _) => Le (c 0) (c 1) (c 2) (c 3) := by prove_up
  (hL.forced ℚ).subst (t := ![f, fun _ => A, fun _ => R, g, h]) fun i => by
    fin_cases i <;> first | assumption | exact .const _

/-- The conditions of the iteration. -/
noncomputable def itP (ℚ : ForcingNotion V) (q₀ N A : V) : V :=
  sep (prod ℚ.P N) fun z => Le ℚ.P ℚ.R (pfst z) q₀ ∧ FP ℚ A (pfst z) (psnd z)

theorem mem_itP {q s : V} : opair q s ∈ itP ℚ q₀ N A ↔ s ∈ N ∧ Le ℚ.P ℚ.R q q₀ ∧ FP ℚ A q s := by
  rw [itP, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.1, h.1⟩, h.2⟩⟩

theorem exists_of_mem_itP {z : V} (hz : z ∈ itP ℚ q₀ N A) : ∃ q s, z = opair q s := by
  obtain ⟨q, s, -, -, rfl⟩ := mem_prod.1 ((mem_sep).1 hz).1
  exact ⟨q, s, rfl⟩

/-- The order of the iteration. -/
noncomputable def itR (ℚ : ForcingNotion V) (q₀ N A R : V) : V :=
  sep (prod (itP ℚ q₀ N A) (itP ℚ q₀ N A)) fun w => Le ℚ.P ℚ.R (pfst (pfst w)) (pfst (psnd w)) ∧
    FR ℚ A R (pfst (pfst w)) (psnd (pfst w)) (psnd (psnd w))

theorem le_it {q s q' s' : V} : Le (itP ℚ q₀ N A) (itR ℚ q₀ N A R) (opair q s) (opair q' s') ↔
    opair q s ∈ itP ℚ q₀ N A ∧ opair q' s' ∈ itP ℚ q₀ N A ∧ Le ℚ.P ℚ.R q q' ∧ FR ℚ A R q s s' := by
  rw [Le, itR, mem_sep, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]
  tauto

/-- The iteration, for a condition `q₀` that forces the names to be a poset, and a set `N` that contains the possible elements of
the name of the poset. -/
theorem exists_mem_itP (hN : ∀ c s, NE ℚ.P A c s → c ∈ N) (G : Generic ℚ) (hq₀ : q₀ ∈ G) {s : G.Ext} (hs : s ∈ G.val A) {q : V}
    (hq : q ∈ G) : ∃ q' s', opair q' s' ∈ itP ℚ q₀ N A ∧ q' ∈ G ∧ Le ℚ.P ℚ.R q' q ∧ s = G.val s' := by
  obtain ⟨c, t, h1, -, rfl⟩ := G.mem_val.1 hs
  have h : UP.{u} fun _ (c : Fin 2 → _) => c 0 ∈ c 1 := by prove_up
  obtain ⟨q₁, hq₁, h2⟩ := h.exists_forced G ![c, A] hs
  obtain ⟨q₂, hq₂, h3, h4⟩ := G.dir hq hq₁
  obtain ⟨q₃, hq₃, h5, h6⟩ := G.dir hq₂ hq₀
  exact ⟨q₃, c, mem_itP.2 ⟨hN c t h1, h6, h6.1, fun H hH => h2 H (H.up hH (ℚ.isPoset.trans h5 h4))⟩, hq₃,
    ℚ.isPoset.trans h5 h3, rfl⟩

/-- The two-step iteration. -/
noncomputable def itF (hq : q₀ ∈ ℚ.P) (hN : ∀ c s, NE ℚ.P A c s → c ∈ N)
    (h0 : ∀ H : Generic ℚ, q₀ ∈ H → IsPoset (H.val A) (H.val R)) : ForcingNotion V where
  P := itP ℚ q₀ N A
  R := itR ℚ q₀ N A R
  isPoset := by
    have hP := ℚ.isPoset
    refine ⟨?_, fun p hp => ?_, fun p q r h1 h2 => ?_⟩
    · obtain ⟨G, hG⟩ := exists_generic ℚ hq
      obtain ⟨s, hs⟩ := (h0 G hG).1
      obtain ⟨q', s', h, -⟩ := exists_mem_itP hN G hG hs hG
      exact ⟨_, h⟩
    · obtain ⟨q, s, rfl⟩ := exists_of_mem_itP hp
      obtain ⟨-, h1, h2⟩ := mem_itP.1 hp
      exact le_it.2 ⟨hp, hp, hP.refl h1.1, h1.1, fun H hH => (h0 H (H.up hH h1)).refl (h2.2 H hH)⟩
    · obtain ⟨p, s, rfl⟩ := exists_of_mem_itP h1.1
      obtain ⟨q, t, rfl⟩ := exists_of_mem_itP h1.2.1
      obtain ⟨r, w, rfl⟩ := exists_of_mem_itP h2.2.1
      obtain ⟨h3, h4, h5, h6⟩ := le_it.1 h1
      obtain ⟨-, h7, h8, h9⟩ := le_it.1 h2
      exact le_it.2 ⟨h3, h7, hP.trans h5 h8, h5.1, fun H hH => (h0 H (H.up hH (mem_itP.1 h3).2.1)).trans (h6.2 H hH)
        (h9.2 H (H.up hH h5))⟩

variable {hq : q₀ ∈ ℚ.P} {hN : ∀ c s, NE ℚ.P A c s → c ∈ N} {h0 : ∀ H : Generic ℚ, q₀ ∈ H → IsPoset (H.val A) (H.val R)}

/-- The generic filter on the iteration that is given by a generic filter on `ℚ` and one on the value of the name. -/
noncomputable def itG (G : Generic ℚ) (hG : q₀ ∈ G) {𝕊 : ForcingNotion G.Ext} (hP : 𝕊.P = G.val A) (hR : 𝕊.R = G.val R)
    (H : Generic 𝕊) : Generic (itF hq hN h0) where
  carrier := {z | z ∈ itP ℚ q₀ N A ∧ ∃ q s, z = opair q s ∧ q ∈ G ∧ G.val s ∈ H}
  mem_P h := h.1
  up := by
    rintro _ p ⟨h1, q, s, rfl, h2, h3⟩ h4
    obtain ⟨q', s', rfl⟩ := exists_of_mem_itP h4.2.1
    obtain ⟨-, h5, h6, h7⟩ := le_it.1 h4
    exact ⟨h5, q', s', rfl, G.up h2 h6, H.up h3 (by rw [hP, hR]; exact h7.2 G h2)⟩
  dir := by
    rintro _ _ ⟨h1, q, s, rfl, h2, h3⟩ ⟨h4, q', s', rfl, h5, h6⟩
    obtain ⟨r, hr, h7, h8⟩ := H.dir h3 h6
    obtain ⟨q₁, hq₁, h9, h10⟩ := G.dir h2 h5
    obtain ⟨c, rfl⟩ := G.val_surjective r
    have hU : UP.{u} fun _ (c : Fin 5 → _) => Le (c 0) (c 1) (c 2) (c 3) ∧ Le (c 0) (c 1) (c 2) (c 4) := by prove_up
    obtain ⟨q₂, s₂, h11, hq₂, h12, h13⟩ := exists_mem_itP hN G hG (hP ▸ H.mem_P hr) hq₁
    rw [h13] at h7 h8 hr
    obtain ⟨q₃, hq₃, h14⟩ := hU.exists_forced G ![A, R, s₂, s, s'] ⟨by rw [hP, hR] at h7; exact h7, by rw [hP, hR] at h8; exact h8⟩
    obtain ⟨q₄, hq₄, h15, h16⟩ := G.dir hq₂ hq₃
    have hT := ℚ.isPoset
    obtain ⟨h17, h18, h19⟩ := mem_itP.1 h11
    have h20 : opair q₄ s₂ ∈ itP ℚ q₀ N A := mem_itP.2 ⟨h17, hT.trans h15 h18, h15.1, fun K hK => h19.2 K (K.up hK h15)⟩
    have h21 := hT.trans h15 h12
    exact ⟨_, ⟨h20, q₄, s₂, rfl, hq₄, hr⟩, le_it.2 ⟨h20, h1, hT.trans h21 h9, h15.1, fun K hK => (h14 K (K.up hK h16)).1⟩,
      le_it.2 ⟨h20, h4, hT.trans h21 h10, h15.1, fun K hK => (h14 K (K.up hK h16)).2⟩⟩
  meets D hD := by
    let D' : V := repl (sep D fun z => z ∈ itP ℚ q₀ N A) fun z => opair (psnd z) (pfst z)
    have hD' : ∀ y, y ∈ G.val (nm D') ↔ ∃ q s, q ∈ G ∧ (opair q s ∈ D ∧ opair q s ∈ itP ℚ q₀ N A) ∧ y = G.val s := fun y => by
      rw [G.mem_val]
      constructor
      · rintro ⟨c, s, h1, h2, rfl⟩
        obtain ⟨z, hz, h3⟩ := (mem_repl).1 (NE_nm.1 h1).2
        obtain ⟨hz, h4⟩ := (mem_sep).1 hz
        obtain ⟨a, b, rfl⟩ := exists_of_mem_itP h4
        rw [psnd_opair, pfst_opair, opair_inj] at h3
        obtain ⟨rfl, rfl⟩ := h3
        exact ⟨_, _, h2, ⟨hz, h4⟩, rfl⟩
      · rintro ⟨q, s, h1, h2, rfl⟩
        exact ⟨s, q, NE_nm.2 ⟨G.mem_P h1, (mem_repl).2 ⟨opair q s, (mem_sep).2 h2, by simp⟩⟩, h1, rfl⟩
    obtain ⟨y, hy, hyH⟩ := H.meets (G.val (nm D')) fun p hp => by
      obtain ⟨q, s, h1, h2, -, rfl⟩ := exists_mem_itP hN G hG (hP ▸ hp) hG
      obtain ⟨q', h3, -, s', h4, h5⟩ := G.meets_below (D := fun q' => ∃ s', (opair q' s' ∈ D ∧ opair q' s' ∈ itP ℚ q₀ N A) ∧ FR ℚ A R q' s' s) (by prove_def) h2
        fun r hr => by
          obtain ⟨h6, h7, h8⟩ := mem_itP.1 h1
          obtain ⟨d, hd, h9⟩ := hD (opair r s) (mem_itP.2 ⟨h6, ℚ.isPoset.trans hr h7, hr.1, fun K hK => h8.2 K (K.up hK hr)⟩)
          obtain ⟨a, b, rfl⟩ := exists_of_mem_itP h9.1
          obtain ⟨-, -, h10, h11⟩ := le_it.1 h9
          exact ⟨a, h10, b, ⟨hd, h9.1⟩, h11⟩
      exact ⟨_, (hD' _).2 ⟨q', s', h3, h4, rfl⟩, by rw [hP, hR]; exact h5.2 G h3⟩
    obtain ⟨q, s, h1, h2, rfl⟩ := (hD' _).1 hy
    exact ⟨_, h2.1, h2.2, q, s, rfl, h1, hyH⟩

variable {G : Generic ℚ} {hG : q₀ ∈ G} {𝕊 : ForcingNotion G.Ext} {hP : 𝕊.P = G.val A} {hR : 𝕊.R = G.val R}
  {H : Generic 𝕊}

theorem mem_itG {q s : V} : opair q s ∈ itG (hq := hq) (hN := hN) (h0 := h0) G hG hP hR H ↔
    opair q s ∈ itP ℚ q₀ N A ∧ q ∈ G ∧ G.val s ∈ H := by
  refine and_congr_right fun _ => ⟨fun ⟨q', s', h, h1⟩ => ?_, fun h => ⟨q, s, rfl, h⟩⟩
  obtain ⟨rfl, rfl⟩ := opair_inj.1 h
  exact h1

/-- The extension by the two filters embeds in the extension by the filter on the iteration. -/
theorem exists_emb (K : Generic (itF hq hN h0)) (hK : K = itG G hG hP hR H) :
    ∃ E : EndEmb H.Ext K.Ext, ∀ x, E (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  have hKm : ∀ q s, opair q s ∈ K ↔ opair q s ∈ itP ℚ q₀ N A ∧ q ∈ G ∧ G.val s ∈ H := fun q s => by rw [hK]; exact mem_itG
  have hKe : ∀ z, z ∈ K → ∃ q s, z = opair q s := fun z hz => exists_of_mem_itP (K.mem_P hz)
  let i := K.chkEmb
  -- the filter `G`
  let g : K.Ext := K.sel (sep (prod ℚ.P (itP ℚ q₀ N A)) fun z => Le ℚ.P ℚ.R (pfst (psnd z)) (pfst z))
  have hg : ∀ q, i q ∈ g ↔ q ∈ G := fun q => by
    simp only [g]
    rw [K.mem_sel]
    constructor
    · rintro ⟨x, p, h1, h2, h3⟩
      obtain rfl := i.eq_iff.1 h3
      obtain ⟨a, b, rfl⟩ := hKe p h2
      have h4 := ((mem_sep).1 h1).2
      rw [psnd_opair, pfst_opair, pfst_opair] at h4
      exact G.up ((hKm _ _).1 h2).2.1 h4
    · intro hq
      obtain ⟨s, hs⟩ := H.exists_mem
      obtain ⟨q', s', h1, h2, h3, rfl⟩ := exists_mem_itP hN G hG (hP ▸ H.mem_P hs) hq
      exact ⟨q, opair q' s', (mem_sep).2 ⟨opair_mem_prod.2 ⟨G.mem_P hq, h1⟩, by simpa using h3⟩, (hKm _ _).2 ⟨h1, h2, hs⟩, rfl⟩
  let e₁ : EndEmb G.Ext K.Ext := Generic.evEmb i hg
  -- the filter `H`
  let h : K.Ext := repl (K.sel (sep (prod N (itP ℚ q₀ N A)) fun z => psnd (psnd z) = pfst z)) (ev g)
  have hh : ∀ s, e₁ s ∈ h ↔ s ∈ H := fun s => by
    simp only [h]
    rw [mem_repl]
    constructor
    · rintro ⟨a, ha, h1⟩
      obtain ⟨x, p, h2, h3, rfl⟩ := K.mem_sel.1 ha
      obtain ⟨q, t, rfl⟩ := hKe p h3
      have h4 := ((mem_sep).1 h2).2
      rw [psnd_opair, pfst_opair, psnd_opair] at h4
      obtain rfl := h4
      obtain rfl : s = G.val t := e₁.eq_iff.1 h1
      exact ((hKm _ _).1 h3).2.2
    · intro hs
      obtain ⟨q', s', h1, h2, h3, rfl⟩ := exists_mem_itP hN G hG (hP ▸ H.mem_P hs) hG
      exact ⟨i s', K.mem_sel.2 ⟨s', opair q' s', (mem_sep).2 ⟨opair_mem_prod.2 ⟨(mem_itP.1 h1).1, h1⟩, by simp⟩,
        (hKm _ _).2 ⟨h1, h2, hs⟩, rfl⟩, rfl⟩
  exact ⟨Generic.evEmb e₁ hh, fun x =>
    (Generic.evEmb_chk e₁ hh _).trans (Generic.evEmb_chk i hg x)⟩

end Iteration

open Iteration in
/-- **Two-step iteration.** For a forcing notion `𝕊` of the extension `V[G]` there is a forcing notion of `V` such that each
extension `V[G][H]` embeds in a generic extension `V[K]` by it, over `V`. -/
theorem Generic.exists_iteration [Countable V] {ℚ : ForcingNotion V} (G : Generic ℚ) (𝕊 : ForcingNotion G.Ext) :
    ∃ ℙ : ForcingNotion V, ∀ H : Generic 𝕊, ∃ K : Generic ℙ, ∃ E : EndEmb H.Ext K.Ext,
      ∀ x, E (H.chkEmb (G.chkEmb x)) = K.chkEmb x := by
  obtain ⟨A, hA⟩ := G.val_surjective 𝕊.P
  obtain ⟨R, hR⟩ := G.val_surjective 𝕊.R
  obtain ⟨N, hN, hN'⟩ := exists_nclosed ℚ.P A
  have hU : UP.{u} fun _ (c : Fin 2 → _) => IsPoset (c 0) (c 1) := by prove_up
  obtain ⟨q₀, hq₀, h0⟩ := hU.exists_forced G ![A, R] (by change IsPoset (G.val A) (G.val R); rw [hA, hR]; exact 𝕊.isPoset)
  exact ⟨itF (G.mem_P hq₀) (hN' A hN) h0, fun H => ⟨itG G hq₀ hA.symm hR.symm H, exists_emb _ rfl⟩⟩

end SetModel
