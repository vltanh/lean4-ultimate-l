module

public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.SetTheory.LargeCardinals

/-!
# The box modality in terms of generic extensions

`BoxExt κ φ a` says that `φ(a)` is true in every generic extension by a `κ`-directed-closed poset. For a countable model it is
equivalent to the definable modality `Box κ φ a` (`boxExt_iff`), and it is invariant under isomorphisms (`box_equiv`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `□^κ φ(a)`: the formula `φ(a)` is true in every generic extension of `V` by a `κ`-directed-closed poset of `V`. -/
def BoxExt (κ : V) (φ : L.BoundedFormula Empty n) (a : Fin n → V) : Prop :=
  ∀ P R : V, IsPoset P R → DirClosed κ P R → ∀ G : Set V, IsGen P R G →
    ∀ (W : Type u) [L.Structure W] [IsZFC W] (i : V → W), IsGenExt G W i → φ.Realize Empty.elim fun k => i (a k)

theorem realize_equiv {W U : Type u} [L.Structure W] [L.Structure U] (e : W ≃[L] U) (φ : L.BoundedFormula Empty n) (a : Fin n → W) :
    φ.Realize Empty.elim (fun k => e (a k)) ↔ φ.Realize Empty.elim a := by
  have := e.toElementaryEmbedding.map_boundedFormula φ Empty.elim a
  rwa [show (e.toElementaryEmbedding ∘ (Empty.elim : Empty → W)) = Empty.elim from funext fun x => x.elim] at this

theorem boxExt_iff [Countable V] {κ : V} {φ : L.BoundedFormula Empty n} {a : Fin n → V} : BoxExt κ φ a ↔ Box κ φ a := by
  rw [box_iff]
  constructor
  · intro h ℙ hℙ G
    exact h ℙ.P ℙ.R ℙ.isPoset hℙ G.carrier G.isGen G.Ext G.chkEmb G.isGenExt
  · intro h P R hP hc G hG W _ _ i hi
    let ℙ : ForcingNotion V := ⟨P, R, hP⟩
    have hG' : IsGen ℙ.P ℙ.R G := hG
    obtain ⟨e, he⟩ := IsGenExt.exists_equiv (G := hG'.generic) hi
    have h1 := h ℙ hc hG'.generic
    rw [← realize_equiv e] at h1
    rwa [show (fun k => i (a k)) = fun k => e (hG'.generic.val (chk (a k))) from funext fun k => (he (a k)).symm]

/-- The box modality is invariant under isomorphisms. -/
theorem box_equiv [Countable V] {U : Type u} [L.Structure U] [IsZFC U] (e : V ≃[L] U) {κ : V} {φ : L.BoundedFormula Empty n}
    {a : Fin n → V} : Box (e κ) φ (fun k => e (a k)) ↔ Box κ φ a := by
  have : Countable U := e.symm.injective.countable
  have key : ∀ {A B : Type u} [L.Structure A] [L.Structure B] [IsZFC A] [IsZFC B] [Countable A] [Countable B] (e : A ≃[L] B) {κ : A}
      {a : Fin n → A}, BoxExt κ φ a → BoxExt (e κ) φ fun k => e (a k) := by
    intro A B _ _ _ _ _ _ e κ a h P' R' hP hc G hG W _ _ i hi
    obtain ⟨P, rfl⟩ := e.surjective P'
    obtain ⟨R, rfl⟩ := e.surjective R'
    have up : ∀ {m : ℕ} {Q : ∀ A : ZModel.{u}, (Fin m → A) → Prop}, UP Q → ∀ c : Fin m → A, Q ⟨B⟩ (fun k => e (c k)) ↔ Q ⟨A⟩ c :=
      fun hQ c => UP.map_iff hQ e.toElementaryEmbedding c
    have hle : ∀ q p, Le (e P) (e R) (e q) (e p) ↔ Le P R q p := fun q p =>
      up (Q := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by prove_up) ![P, R, q, p]
    refine h P R ((up (Q := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) ![P, R]).1 hP)
      ((up (Q := fun _ c => DirClosed (c 0) (c 1) (c 2)) (by prove_up) ![κ, P, R]).1 hc) {p | e p ∈ G}
      ⟨fun p hp => (mem_equiv e).1 (hG.subset _ hp), fun p q hp hpq => hG.up _ _ hp ((hle _ _).2 hpq), fun p q hp hq => ?_,
        fun D hD => ?_⟩ W (i ∘ e) ⟨fun x y => (hi.mem_iff _ _).trans (mem_equiv e), fun x w hw => ?_, ?_⟩
    · obtain ⟨r', hr, h1, h2⟩ := hG.dir _ _ hp hq
      obtain ⟨r, rfl⟩ := e.surjective r'
      exact ⟨r, hr, (hle _ _).1 h1, (hle _ _).1 h2⟩
    · obtain ⟨d', hd, h1⟩ := hG.meets (e D) fun p' hp => by
        obtain ⟨p, rfl⟩ := e.surjective p'
        obtain ⟨d, hd, h1⟩ := hD p ((mem_equiv e).1 hp)
        exact ⟨e d, (mem_equiv e).2 hd, (hle _ _).2 h1⟩
      obtain ⟨d, rfl⟩ := e.surjective d'
      exact ⟨d, (mem_equiv e).1 hd, h1⟩
    · obtain ⟨y', rfl⟩ := hi.trans _ _ hw
      obtain ⟨y, rfl⟩ := e.surjective y'
      exact ⟨y, rfl⟩
    · obtain ⟨g, hg, hmin⟩ := hi.minimal
      refine ⟨g, fun w => (hg w).trans ⟨fun ⟨p', hp, h1⟩ => ?_, fun ⟨p, hp, h1⟩ => ⟨e p, hp, h1⟩⟩, fun N h1 h2 h3 h4 =>
        hmin N h1 (fun x' => ?_) h3 h4⟩
      · obtain ⟨p, rfl⟩ := e.surjective p'
        exact ⟨p, hp, h1⟩
      · obtain ⟨x, rfl⟩ := e.surjective x'
        exact h2 x
  rw [← boxExt_iff, ← boxExt_iff]
  refine ⟨fun h => ?_, key e⟩
  have := key e.symm h
  simpa using this

end SetModel
