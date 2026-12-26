module

public import UltimateL.Basic.Determinacy.CodingComplexity
public import UltimateL.Basic.Suslin.SuslinTrees

/-!
# A largest class of Suslin sets

Let `𝒮` be the set `susC` of the Suslin sets of reals of a model of ZF, and `Λ` the set `scsC` of the sets of reals that are Suslin and co-Suslin.

* `SuslinTop V`: there are a regular uncountable cardinal `δ < Θ`, a set of reals `X` whose complement is not Suslin, a tree on `ω × δ` with projection `X`, and a norm `φ` of `X` onto `δ`
  whose relations are Suslin, such that every Suslin set is a continuous preimage of `X`. The class `𝒮` is closed under continuous preimages, countable unions and intersections, both real
  quantifiers and unions of length `δ`; the class of the complements is closed under unions of length less than `δ`. A set in `Λ` is the projection of a tree on `ω × l` for some `l < δ`, and a
  relation in `Λ` has a uniformization in `Λ`.
* `inP_scsC_iff`: a property of reals is given by a set in `Λ` if and only if it and its negation are given by sets in `𝒮`.
* `SuslinTop.isSdPtCl`: `Λ` is a pointclass that is closed under complements.
* `SuslinTop.scs_le`, `SuslinTop.long`: the sets `{x ∈ X : φ(x) ≤ α}`, `α < δ`, are in `Λ`, and each ordinal below `δ` is the length of a norm on a set in `Λ` whose relations are in `Λ`.

## References

* A. S. Kechris, W. H. Woodin and others, *Scales and Suslin cardinals*, Cabal Seminar.
* P. B. Larson, *Extensions of the axiom of determinacy*.
-/

@[expose] public section

namespace SetModel

universe u

section Classes

variable (V : Type u) [L.Structure V] [IsZF V]

/-- The set of the Suslin sets of reals. -/
noncomputable def susC : V := sep (power (Rl V)) IsSuslin

/-- The set of the sets of reals that are Suslin and co-Suslin. -/
noncomputable def scsC : V := sep (power (Rl V)) SCS

variable {V} {A : V}

@[defn] protected theorem DP.scs {n : ℕ} {f : (Fin n → V) → V} (hf : DT f) : DP fun c => SCS (f c) := by unfold SetModel.SCS; prove_def

theorem mem_susC : A ∈ susC V ↔ IsSuslin A := by
  rw [susC, mem_sep, mem_power]; exact ⟨fun h => h.2, fun h => ⟨h.subset, h⟩⟩

theorem mem_scsC : A ∈ scsC V ↔ SCS A := by
  rw [scsC, mem_sep, mem_power]; exact ⟨fun h => h.2, fun h => ⟨h.subset, h⟩⟩

end Classes

/-- A largest class of Suslin sets of reals, with a complete set `X`, a norm `φ` of `X` onto `δ` and a tree `T` on `ω × δ` with projection `X`. -/
structure SuslinTop (V : Type u) [L.Structure V] [IsZF V] where
  /-- The length of the norm. -/
  δ : V
  /-- The complete Suslin set. -/
  X : V
  /-- The norm on the complete set. -/
  φ : V
  /-- The tree of the complete set. -/
  T : V
  reg : IsReg δ
  unc : (omega : V) ∈ δ
  lt_theta : ∀ θ : V, IsTheta θ → δ ∈ θ
  sub : X ⊆ Rl V
  norm : IsNm X φ δ
  tree : IsTreeOn T δ
  proj_eq : X = proj T δ
  not_sus : ¬ IsSuslin (Rl V \ X)
  le_sus : IsSuslin (sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ⊆ app φ (odd w)))
  lt_sus : IsSuslin (sep (Rl V) fun w => evn w ∈ X ∧ (odd w ∉ X ∨ app φ (evn w) ∈ app φ (odd w)))
  ptCl : IsPtCl (susC V)
  all : ∀ A : V, IsSuslin A → IsSuslin (sep (Rl V) fun x => ∀ y, y ∈ Rl V → jn x y ∈ A)
  union : ∀ B : V, (∀ α, α ∈ δ → IsSuslin (app B α)) → IsSuslin (bigU δ (app B))
  union_lt : ∀ γ, γ ∈ δ → ∀ B : V, (∀ α, α ∈ γ → app B α ⊆ Rl V ∧ IsSuslin (Rl V \ app B α)) → IsSuslin (Rl V \ bigU γ (app B))
  complete : ∀ A : V, IsSuslin A → ∃ f, IsCts f ∧ A = pre (Rl V) f X
  small : ∀ A : V, SCS A → ∃ l, l ∈ δ ∧ IsSus l A
  unif : ∀ E : V, SCS E → ∃ F, SCS F ∧ F ⊆ E ∧ ∀ y, y ∈ Rl V → (∃ z, z ∈ Rl V ∧ jn y z ∈ E) → ∃! z, z ∈ Rl V ∧ jn y z ∈ F

section Lemmas

variable {V : Type u} [L.Structure V] [IsZF V] {P : V → Prop}

/-- A property of reals is given by a Suslin and co-Suslin set if and only if it and its negation are given by Suslin sets. -/
theorem inP_scsC_iff : InP (scsC V) P ↔ InP (susC V) P ∧ InP (susC V) fun v => ¬ P v := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨⟨A, mem_susC.2 (mem_scsC.1 hA).1, h⟩, _, mem_susC.2 (mem_scsC.1 hA).2, fun v hv => by rw [mem_sdiff, and_iff_right hv, h v hv]⟩
  · rintro ⟨⟨A, hA, h⟩, B, hB, h'⟩
    refine ⟨A, mem_scsC.2 ⟨mem_susC.1 hA, ?_⟩, h⟩
    rw [show Rl V \ A = B from SetModel.ext fun v => ?_]
    · exact mem_susC.1 hB
    · rw [mem_sdiff]
      exact ⟨fun hv => (h' v hv.1).2 fun h1 => hv.2 ((h v hv.1).2 h1), fun hv => ⟨(mem_susC.1 hB).subset v hv, fun h1 =>
        (h' v ((mem_susC.1 hB).subset v hv)).1 hv ((h v ((mem_susC.1 hB).subset v hv)).1 h1)⟩⟩

theorem InP.sus (h : InP (scsC V) P) : InP (susC V) P := (inP_scsC_iff.1 h).1

theorem InP.sus_not (h : InP (scsC V) P) : InP (susC V) fun v => ¬ P v := (inP_scsC_iff.1 h).2

namespace SuslinTop

variable (S : SuslinTop V)

include S in
/-- The Suslin and co-Suslin sets are a pointclass that is closed under complements. -/
theorem isSdPtCl : IsSdPtCl (scsC V) where
  sub A hA := (mem_scsC.1 hA).subset
  pre f A hf hA := mem_scsC.2 ((mem_scsC.1 hA).pre hf)
  clopen O hO hO' := mem_scsC.2 hO.scs
  union B hB := by
    refine mem_scsC.2 ⟨mem_susC.1 (S.ptCl.union B fun n hn => mem_susC.2 (mem_scsC.1 (hB n hn)).1), ?_⟩
    have h1 : ∀ n, n ∈ (omega : V) → app (lam omega fun n => Rl V \ app B n) n = Rl V \ app B n := fun n hn => app_lam hn
    have h2 := mem_susC.1 (S.ptCl.inter (lam omega fun n => Rl V \ app B n) fun n hn => by rw [h1 n hn]; exact mem_susC.2 (mem_scsC.1 (hB n hn)).2)
    rwa [show sep (Rl V) (fun x => ∀ n, n ∈ (omega : V) → x ∈ app (lam omega fun n => Rl V \ app B n) n) = Rl V \ bigU omega (app B) from SetModel.ext fun x => ?_] at h2
    rw [mem_sep, mem_sdiff, mem_bigU]
    refine and_congr_right fun hx => ?_
    constructor
    · rintro h3 ⟨n, hn, h4⟩; have h5 := h3 n hn; rw [h1 n hn, mem_sdiff] at h5; exact h5.2 h4
    · intro h3 n hn; rw [h1 n hn, mem_sdiff]; exact ⟨hx, fun h4 => h3 ⟨n, hn, h4⟩⟩
  inter B hB := by
    refine mem_scsC.2 ⟨mem_susC.1 (S.ptCl.inter B fun n hn => mem_susC.2 (mem_scsC.1 (hB n hn)).1), ?_⟩
    have h1 : ∀ n, n ∈ (omega : V) → app (lam omega fun n => Rl V \ app B n) n = Rl V \ app B n := fun n hn => app_lam hn
    have h2 := mem_susC.1 (S.ptCl.union (lam omega fun n => Rl V \ app B n) fun n hn => by rw [h1 n hn]; exact mem_susC.2 (mem_scsC.1 (hB n hn)).2)
    rwa [show bigU omega (app (lam omega fun n => Rl V \ app B n)) = Rl V \ sep (Rl V) (fun x => ∀ n, n ∈ (omega : V) → x ∈ app B n) from SetModel.ext fun x => ?_] at h2
    rw [mem_sdiff, mem_sep, mem_bigU]
    constructor
    · rintro ⟨n, hn, h3⟩; rw [h1 n hn, mem_sdiff] at h3; exact ⟨h3.1, fun h4 => h3.2 (h4.2 n hn)⟩
    · rintro ⟨h3, h4⟩
      by_contra h5
      exact h4 ⟨h3, fun n hn => by_contra fun h6 => h5 ⟨n, hn, by rw [h1 n hn, mem_sdiff]; exact ⟨h3, h6⟩⟩⟩
  ex A hA := by
    refine mem_scsC.2 ⟨(mem_scsC.1 hA).1.ex, ?_⟩
    have h2 := S.all _ (mem_scsC.1 hA).2
    rwa [show sep (Rl V) (fun x => ∀ y, y ∈ Rl V → jn x y ∈ Rl V \ A) = Rl V \ sep (Rl V) (fun x => ∃ y, y ∈ Rl V ∧ jn x y ∈ A) from SetModel.ext fun x => ?_] at h2
    rw [mem_sep, mem_sdiff, mem_sep]
    refine and_congr_right fun hx => ?_
    constructor
    · rintro h3 ⟨-, y, hy, h4⟩; exact (mem_sdiff.1 (h3 y hy)).2 h4
    · intro h3 y hy; exact mem_sdiff.2 ⟨jn_mem hx hy, fun h4 => h3 ⟨hx, y, hy, h4⟩⟩
  compl A hA := mem_scsC.2 (mem_scsC.1 hA).compl

theorem inP_le : InP (susC V) fun w => evn w ∈ S.X ∧ (odd w ∉ S.X ∨ app S.φ (evn w) ⊆ app S.φ (odd w)) := inP_sep (mem_susC.2 S.le_sus)

theorem inP_lt : InP (susC V) fun w => evn w ∈ S.X ∧ (odd w ∉ S.X ∨ app S.φ (evn w) ∈ app S.φ (odd w)) := inP_sep (mem_susC.2 S.lt_sus)

theorem inP_X : InP (susC V) fun v => v ∈ S.X := .of_mem (mem_susC.2 ⟨_, _, S.reg.1.1, S.tree, S.proj_eq⟩)

/-- The initial parts of the norm of the complete set are Suslin and co-Suslin. -/
theorem inP_mem {l : V} (hl : l ∈ S.δ) : InP (scsC V) fun v => v ∈ S.X ∧ app S.φ v ∈ l := by
  obtain ⟨x, hx, rfl⟩ := S.norm.2.2 l hl
  have hΓ := S.ptCl
  have hx' := S.sub x hx
  have h1 := S.inP_le
  have h2 := S.inP_lt
  refine inP_scsC_iff.2 ⟨(hΓ.comp h2 (hΓ.inR_jn hΓ.inR_id (hΓ.inR_const hx'))).congr fun v hv => ?_, (hΓ.comp h1 (hΓ.inR_jn (hΓ.inR_const hx') hΓ.inR_id)).congr fun v hv => ?_⟩
  · rw [evn_jn hv hx', odd_jn hv hx']; simp only [hx, not_true_eq_false, false_or]
  · rw [evn_jn hx' hv, odd_jn hx' hv, and_iff_right hx, not_and_or]
    by_cases h3 : v ∈ S.X
    · rw [(S.norm.isOrd_app h3).not_mem_iff (S.norm.isOrd_app hx)]
    · simp only [h3, not_false_eq_true, true_or]

/-- The initial parts of the complete set are Suslin and co-Suslin. -/
theorem scs_le {α : V} (hα : α ∈ S.δ) : SCS (sep S.X fun x => app S.φ x ⊆ α) := by
  have h1 := S.reg.1.1.mem hα
  rw [← mem_scsC]
  refine InP.mem S.isSdPtCl.toIsPtCl ((S.inP_mem (S.reg.1.2.2 α hα)).congr fun v _ => ?_) fun x hx => S.sub x ((mem_sep).1 hx).1
  rw [mem_sep]
  exact and_congr_right fun hv => ((S.norm.isOrd_app hv).mem_succ_iff h1).symm

/-- **Each ordinal below `δ` is the length of a norm on a set in `Λ` whose relations are in `Λ`.** -/
theorem long {l : V} (hl : l ∈ S.δ) : ∃ Y π, IsNm Y π l ∧ InP (scsC V) (fun v => v ∈ Y) ∧
    InP (scsC V) (fun w => evn w ∈ Y ∧ (odd w ∉ Y ∨ app π (evn w) ⊆ app π (odd w))) ∧ InP (scsC V) fun w => evn w ∈ Y ∧ (odd w ∉ Y ∨ app π (evn w) ∈ app π (odd w)) := by
  obtain ⟨Y, π, hY, hπf, hπ⟩ : ∃ Y π : V, (∀ v, v ∈ Y ↔ v ∈ S.X ∧ app S.φ v ∈ l) ∧ IsFn π Y ∧ ∀ v, v ∈ Y → app π v = app S.φ v :=
    ⟨sep S.X fun x => app S.φ x ∈ l, lam (sep S.X fun x => app S.φ x ∈ l) (app S.φ), fun _ => mem_sep, isFn_lam _, fun _ hv => app_lam hv⟩
  have h0 : InP (scsC V) fun v => v ∈ Y := (S.inP_mem hl).congr fun v _ => hY v
  have hΓ := S.ptCl
  have h0' := h0.sus
  have h0n := h0.sus_not
  have h1 := S.inP_le
  have h2 := S.inP_lt
  have h1' := hΓ.comp h1 (hΓ.inR_jn (hΓ.inR_odd hΓ.inR_id) (hΓ.inR_evn hΓ.inR_id))
  have h2' := hΓ.comp h2 (hΓ.inR_jn (hΓ.inR_odd hΓ.inR_id) (hΓ.inR_evn hΓ.inR_id))
  have hE : ∀ {P : V → Prop}, InP (susC V) P → InP (susC V) fun w => P (evn w) := fun h => hΓ.comp h (hΓ.inR_evn hΓ.inR_id)
  have hO : ∀ {P : V → Prop}, InP (susC V) P → InP (susC V) fun w => P (odd w) := fun h => hΓ.comp h (hΓ.inR_odd hΓ.inR_id)
  have hn : ∀ {a b}, a ∈ Y → b ∈ Y → (¬ app π a ⊆ app π b ↔ app S.φ b ∈ app S.φ a) ∧ (¬ app π a ∈ app π b ↔ app S.φ b ⊆ app S.φ a) := fun {a b} ha hb => by
    have ha' := S.norm.isOrd_app ((hY a).1 ha).1
    have hb' := S.norm.isOrd_app ((hY b).1 hb).1
    rw [hπ a ha, hπ b hb]
    exact ⟨by rw [← hb'.not_mem_iff ha', not_not], ha'.not_mem_iff hb'⟩
  refine ⟨Y, π, ⟨S.reg.1.1.mem hl, hπf.isFunc fun v hv => by rw [hπ v hv]; exact ((hY v).1 hv).2, fun β hβ => ?_⟩, h0,
    inP_scsC_iff.2 ⟨(hΓ.and (hE h0') (hΓ.or (hO h0n) h1)).congr fun w hw => ?_, (hΓ.or (hE h0n) (hΓ.and (hO h0') h2')).congr fun w hw => ?_⟩,
    inP_scsC_iff.2 ⟨(hΓ.and (hE h0') (hΓ.or (hO h0n) h2)).congr fun w hw => ?_, (hΓ.or (hE h0n) (hΓ.and (hO h0') h1')).congr fun w hw => ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := S.norm.2.2 β (S.reg.1.1.1 _ hl _ hβ)
    exact ⟨x, (hY x).2 ⟨hx, hβ⟩, hπ x ((hY x).2 ⟨hx, hβ⟩)⟩
  · refine and_congr_right fun h3 => ?_
    by_cases h4 : odd w ∈ Y
    · have h5 := ((hY _).1 h3).1
      have h6 := ((hY _).1 h4).1
      rw [hπ _ h3, hπ _ h4]; tauto
    · tauto
  · rw [evn_jn (odd_mem hw) (evn_mem hw), odd_jn (odd_mem hw) (evn_mem hw)]
    by_cases h3 : evn w ∈ Y
    · by_cases h4 : odd w ∈ Y
      · have h5 := ((hY _).1 h3).1
        have h6 := ((hY _).1 h4).1
        have h7 := (hn h3 h4).1
        tauto
      · tauto
    · tauto
  · refine and_congr_right fun h3 => ?_
    by_cases h4 : odd w ∈ Y
    · have h5 := ((hY _).1 h3).1
      have h6 := ((hY _).1 h4).1
      rw [hπ _ h3, hπ _ h4]; tauto
    · tauto
  · rw [evn_jn (odd_mem hw) (evn_mem hw), odd_jn (odd_mem hw) (evn_mem hw)]
    by_cases h3 : evn w ∈ Y
    · by_cases h4 : odd w ∈ Y
      · have h5 := ((hY _).1 h3).1
        have h6 := ((hY _).1 h4).1
        have h7 := (hn h3 h4).2
        tauto
      · tauto
    · tauto

end SuslinTop

end Lemmas

end SetModel
