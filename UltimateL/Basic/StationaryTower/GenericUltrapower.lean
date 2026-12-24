module

public import UltimateL.Basic.Forcing.GenericExtension
public import UltimateL.Basic.StationaryTower.Ordinals
public import UltimateL.Basic.StationaryTower.ExistsCollapse

/-!
# The collapsed generic ultrapower

`J` is a generic filter on a stationary tower and `W`, with the embedding `i`, is the generic extension `V[J]`. A map `π` from the functions
of `V` with domain in `J` to `W` with the property `IsUltMap J i π` sends such a function `f` to the point of the transitive model `M ⊆ V[J]` that
represents `[f]` in the Mostowski collapse of the generic ultrapower `Ult(V, J)`. The model `M` is `ultM J π`, and `j(x)` is the value of `π` at any
function with the constant value `x`.

Collapses of the constructed ultrapower `(J.uf h).Ult` in the model of names give such maps, and all of them arise in this way
(`IsUltMap.exists_isCollapse`, `Generic.IsCollapse.isUltMap`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

section Defs

variable {V : Type u} [L.Structure V] [IsZF V]

/-- `f` is a function of `V` with domain in the family `J`. -/
def IsFnOn (J : Set V) (f : V) : Prop := ∃ a, a ∈ J ∧ IsFn f a

/-- `π` is the Mostowski collapse of the ultrapower of `V` by the generic filter `J` of a stationary tower, onto a transitive class of `V[J] = W`, as a
function of the representatives: `π f = [f]`. The functions `f` and `g` are compared at the elements of a common refinement `c ∈ J` of their domains. The last
clause says that the restriction of `π` to any set of `V` belongs to `W`. -/
structure IsUltMap {W : Type u} [L.Structure W] [IsZF W] (J : Set V) (i : V → W) (π : V → W) : Prop where
  mem_iff : ∀ f g, IsFnOn J f → IsFnOn J g → (π f ∈ π g ↔ ∃ c, c ∈ J ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
    ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈ app g (x ∩ sUnion (dom g)))
  eq_iff : ∀ f g, IsFnOn J f → IsFnOn J g → (π f = π g ↔ ∃ c, c ∈ J ∧ Pr c (dom f) ∧ Pr c (dom g) ∧
    ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) = app g (x ∩ sUnion (dom g)))
  trans : ∀ f, IsFnOn J f → ∀ z, z ∈ π f → ∃ g, IsFnOn J g ∧ z = π g
  amenable : ∀ S : V, ∃ g : W, ∀ f, IsFnOn J f → f ∈ S → ∀ y, opair (i f) y ∈ g ↔ y = π f

/-- The model `M`: the class of the values of `π`. -/
def ultM {W : Type u} [L.Structure W] (J : Set V) (π : V → W) : L.Substructure W := classSub fun w => ∃ f, IsFnOn J f ∧ w = π f

/-- `y` is the image `j(x)` of `x` under the generic embedding. -/
def IsJ {W : Type u} (J : Set V) (π : V → W) (x : V) (y : W) : Prop := ∃ a, a ∈ J ∧ y = π (lam a fun _ => x)

end Defs

variable {V : Type u} [L.Structure V]

section ZFC

variable [IsZFC V] {δ : V} {ℙ : ForcingNotion V} {J : Generic ℙ} {hℙ : IsTower δ ℙ}
  {W : Type u} [L.Structure W] [IsZFC W] {i : V → W}

/-- The class of a function in the constructed ultrapower. -/
noncomputable def ucls (J : Generic ℙ) (hℙ : IsTower δ ℙ) {f : V} (h : IsFnOn J.carrier f) : (J.uf hℙ).Ult := (J.uf hℙ).cls ⟨f, h⟩

theorem ucls_mem_iff {f g : V} (hf : IsFnOn J.carrier f) (hg : IsFnOn J.carrier g) : ucls J hℙ hf ∈ ucls J hℙ hg ↔
    ∃ c, c ∈ J.carrier ∧ Pr c (dom f) ∧ Pr c (dom g) ∧ ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) ∈ app g (x ∩ sUnion (dom g)) :=
  (J.uf hℙ).cls_mem (f := ⟨f, hf⟩) (g := ⟨g, hg⟩)

theorem ucls_eq_iff {f g : V} (hf : IsFnOn J.carrier f) (hg : IsFnOn J.carrier g) : ucls J hℙ hf = ucls J hℙ hg ↔
    ∃ c, c ∈ J.carrier ∧ Pr c (dom f) ∧ Pr c (dom g) ∧ ∀ x, x ∈ c → app f (x ∩ sUnion (dom f)) = app g (x ∩ sUnion (dom g)) :=
  TowerUF.cls_eq (J := J.uf hℙ) (f := ⟨f, hf⟩) (g := ⟨g, hg⟩)

theorem exists_ucls (x : (J.uf hℙ).Ult) : ∃ f, ∃ h : IsFnOn J.carrier f, x = ucls J hℙ h := by
  obtain ⟨⟨f, h⟩, rfl⟩ := (J.uf hℙ).cls_surjective x
  exact ⟨f, h, rfl⟩

theorem ucls_const {a x : V} (ha : a ∈ J) : ∃ h : IsFnOn J.carrier (lam a fun _ => x), ucls J hℙ h = (J.uf hℙ).j x := by
  have h1 : IsFn (lam a fun _ => x) a := isFn_lam a
  refine ⟨⟨a, ha, h1⟩, (J.uf hℙ).cls_eq.2 ?_⟩
  obtain ⟨c, hc, h2, h3⟩ := (J.uf hℙ).dir a _ ha ((J.uf hℙ).cst x).dm_mem
  have h4 : TowerUF.Fnc.dm (J := J.uf hℙ) ⟨lam a fun _ => x, a, ha, h1⟩ = a := h1.dom_eq
  refine ⟨c, hc, h4.symm ▸ h2, h3, fun z hz => ?_⟩
  rw [(J.uf hℙ).cst_ev x h3 hz]
  change app (lam a fun _ => x) (z ∩ sUnion (dom (lam a fun _ => x))) = x
  rw [h1.dom_eq]
  exact app_lam (h2.2 z hz)

/-- The map given by a collapse of the constructed ultrapower. -/
theorem Generic.IsCollapse.isUltMap {ρ : (J.uf hℙ).Ult → J.Ext} (hρ : J.IsCollapse hℙ ρ) (e : J.Ext ≃[L] W)
    (he : ∀ x, e (J.chkEmb x) = i x) {π : V → W} (hπ : ∀ f (h : IsFnOn J.carrier f), π f = e (ρ (ucls J hℙ h))) :
    IsUltMap J.carrier i π where
  mem_iff f g hf hg := by
    rw [hπ f hf, hπ g hg, mem_equiv, hρ.mem_iff, ucls_mem_iff]
  eq_iff f g hf hg := by
    rw [hπ f hf, hπ g hg, e.injective.eq_iff]; exact (hρ.emb.inj.eq_iff (a := ucls J hℙ hf) (b := ucls J hℙ hg)).trans (ucls_eq_iff hf hg)
  trans f hf z hz := by
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [hπ f hf, mem_equiv] at hz
    obtain ⟨y, rfl⟩ := hρ.trans _ _ hz
    obtain ⟨g, hg, rfl⟩ := exists_ucls y
    exact ⟨g, hg, (hπ g hg).symm⟩
  amenable S := by
    obtain ⟨g, hg⟩ := hρ.amenable S
    refine ⟨e g, fun f hf hfS y => ?_⟩
    obtain ⟨y, rfl⟩ := e.surjective y
    have h1 : opair (i f) (e y) = e (opair (J.chkEmb f) y) := by
      rw [← he]; exact ((equiv_opair e _ _)).symm
    rw [h1, mem_equiv, hπ f hf, e.injective.eq_iff]
    exact hg ⟨f, hf⟩ hfS y

/-- Every map with the property comes from a collapse of the constructed ultrapower. -/
theorem IsUltMap.exists_isCollapse {π : V → W} (h : IsUltMap J.carrier i π) (e : J.Ext ≃[L] W) (he : ∀ x, e (J.chkEmb x) = i x) :
    ∃ ρ : (J.uf hℙ).Ult → J.Ext, J.IsCollapse hℙ ρ ∧ ∀ f (h : IsFnOn J.carrier f), π f = e (ρ (ucls J hℙ h)) := by
  obtain ⟨ρ, hρ'⟩ : ∃ ρ : (J.uf hℙ).Ult → J.Ext, ∀ f (h : IsFnOn J.carrier f), ρ (ucls J hℙ h) = e.symm (π f) :=
    ⟨Quotient.lift (fun f : (J.uf hℙ).Fnc => e.symm (π f.1)) fun f g hfg =>
      congrArg e.symm ((h.eq_iff f.1 g.1 f.2 g.2).2 hfg), fun _ _ => rfl⟩
  have hρ : ∀ f (h : IsFnOn J.carrier f), π f = e (ρ (ucls J hℙ h)) := fun f h => by
    rw [hρ' f h]; exact (e.apply_symm_apply (π f)).symm
  refine ⟨ρ, ⟨fun x y => ?_, fun x z hz => ?_, fun S => ?_⟩, hρ⟩
  · obtain ⟨f, hf, rfl⟩ := exists_ucls x
    obtain ⟨g, hg, rfl⟩ := exists_ucls y
    rw [← mem_equiv e, ← hρ, ← hρ, h.mem_iff f g hf hg, ucls_mem_iff]
  · obtain ⟨f, hf, rfl⟩ := exists_ucls x
    rw [← mem_equiv e, ← hρ] at hz
    obtain ⟨g, hg, h1⟩ := h.trans f hf _ hz
    exact ⟨ucls J hℙ hg, e.injective (h1.trans (hρ g hg))⟩
  · obtain ⟨g, hg⟩ := h.amenable S
    refine ⟨e.symm g, fun f hfS y => ?_⟩
    have h1 : opair (i f.1) (e y) = e (opair (J.chkEmb f.1) y) := by
      rw [← he]; exact ((equiv_opair e _ _)).symm
    rw [← mem_equiv e, e.apply_symm_apply]
    have h2 := hg f.1 f.2 hfS (e y)
    rw [h1, hρ f.1 f.2, e.injective.eq_iff] at h2
    exact h2

end ZFC

end SetModel
