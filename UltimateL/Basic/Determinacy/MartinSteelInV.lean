module

public import UltimateL.Basic.Determinacy.MartinSteel
public import UltimateL.Basic.Determinacy.TallLevels

/-!
# The theorem of Martin and Steel for systems of measures

* `RkO Γ Z l x ρ`: the functions `ρ_k : Z → Ord` decrease along the relation `Γ` for the restrictions of `x`.
* `exists_homSys`: let `δ` be a Woodin cardinal, and let `ν` be a system of ultrafilters on `Z` that are complete for partitions into `V_δ` pieces and are connected by
  the projections `Γ`. Then the set of the sequences `x` that have such functions `ρ` is the projection of a tree with a homogeneity system for each `κ ∈ δ`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989), Theorem 5.11.
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ} {Γ Z l x ρ : V}

section ZF

variable [IsZF V]

/-- The functions `ρ_k` on `Z` have ordinal values and decrease along `Γ` for the restrictions of `x`. -/
def RkO (Γ Z l x ρ : V) : Prop := (∀ k, k ∈ (omega : V) → ∀ f, f ∈ Z → IsOrd (app (app ρ k) f)) ∧
  ∀ k, k ∈ (omega : V) → ∀ f g, opair (rst x (succ k)) (opair f g) ∈ Γ → app l (rst x (succ k)) ≠ ∅ →
    app (app ρ (succ k)) f ∈ app (app ρ (app l (rst x (succ k)))) g

@[defn] protected theorem DP.rkO {f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => RkO (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.RkO; prove_def

theorem RkB.mono {β β' : V} (h : RkB Γ Z l β x ρ) (hβ : β ⊆ β') : RkB Γ Z l β' x ρ := ⟨fun k hk f hf => hβ _ (h.1 k hk f hf), h.2⟩

theorem RkB.rkO {β : V} (h : RkB Γ Z l β x ρ) (hβ : IsOrd β) : RkO Γ Z l x ρ := ⟨fun k hk f hf => hβ.mem (h.1 k hk f hf), h.2⟩

theorem RkO.exists_rkB (h : RkO Γ Z l x ρ) : ∃ β, IsOrd β ∧ RkB Γ Z l β x ρ := by
  refine ⟨bigU omega fun k => bigU Z fun f => succ (app (app ρ k) f), isOrd_sUnion fun α hα => ?_, fun k hk f hf => ?_, h.2⟩
  · obtain ⟨k, hk, e⟩ := (mem_repl).1 hα
    rw [e]
    refine isOrd_sUnion fun α hα => ?_
    obtain ⟨f, hf, e⟩ := (mem_repl).1 hα
    rw [e]; exact (h.1 k hk f hf).succ
  · exact (mem_bigU).2 ⟨k, hk, (mem_bigU).2 ⟨f, hf, mem_succ.2 (.inr rfl)⟩⟩

/-- The rank functions of all sequences are bounded by one ordinal. -/
theorem exists_rkB_bound (Γ Z l S : V) : ∃ β : V, IsOrd β ∧ ∀ x, IsFunc x omega S → (∃ ρ, RkO Γ Z l x ρ) → ∃ ρ, RkB Γ Z l β x ρ := by
  obtain ⟨b, hb⟩ := exists_collection (F := fun x β => IsOrd β ∧ ((∃ ρ, RkO Γ Z l x ρ) → ∃ ρ, RkB Γ Z l β x ρ)) (funcs omega S) fun x _ => by
    by_cases h : ∃ ρ, RkO Γ Z l x ρ
    · obtain ⟨ρ, h⟩ := h
      obtain ⟨β, hβ, h1⟩ := h.exists_rkB
      exact ⟨β, hβ, fun _ => ⟨ρ, h1⟩⟩
    · exact ⟨∅, isOrd_empty, fun h' => (h h').elim⟩
  refine ⟨bigU b rk, isOrd_sUnion fun α hα => ?_, fun x hx h => ?_⟩
  · obtain ⟨y, -, e⟩ := (mem_repl).1 hα
    rw [e]; exact isOrd_rk y
  · obtain ⟨β, hβ, h1, h2⟩ := hb x (mem_funcs.2 hx)
    obtain ⟨ρ, h3⟩ := h2 h
    exact ⟨ρ, h3.mono fun z hz => (mem_bigU).2 ⟨β, hβ, by rwa [rk_ord h1]⟩⟩

theorem mem_of_opair_mem_Vs {a b θ : V} (hθ : IsLim θ) (h : opair a b ∈ Vs θ) : a ∈ Vs θ ∧ b ∈ Vs θ := by
  have hT := isTrans_Vs hθ.1
  have h1 : upair a b ∈ Vs θ := hT _ h _ (by simp [opair])
  exact ⟨hT _ h1 _ (by simp), hT _ h1 _ (by simp)⟩

theorem ord_of_mem_Vs {α θ : V} (hθ : IsLim θ) (hα : IsOrd α) (h : α ∈ Vs θ) : α ∈ θ := by
  have := (SetModel.mem_Vs hθ.1).1 h
  rwa [rk_ord hα] at this

theorem FinSeq_mem_Vs {θ S : V} (hθ : IsLim θ) (hω : omega ∈ θ) (hS : S ∈ Vs θ) : FinSeq S ∈ Vs θ := by
  refine isTrans_mem_Vs hθ (fun s hs => ?_) (power_mem_Vs hθ (prod_mem_Vs hθ (ord_mem_Vs hθ hω) hS))
  obtain ⟨k, hk, hs⟩ := mem_FinSeq.1 hs
  refine mem_power.2 fun p hp => ?_
  obtain ⟨i, x, hi, hx, rfl⟩ := mem_prod.1 (hs.1 p hp)
  exact opair_mem_prod.2 ⟨mem_omega_subset hk _ hi, hx⟩

theorem subset_Vs_rk (x : V) : x ⊆ Vs (rk x) := fun _ hz => (SetModel.mem_Vs (isOrd_rk x)).2 (rk_mem hz)

end ZF

section ZFC

variable [IsZFC V]

/-- **The theorem of Martin and Steel**, for systems of measures that are connected by projections. -/
theorem exists_homSys {δ κ S Γ Z ν l : V} (hδ : HasStrongEmb δ) (hκ : IsOrd κ) (hω : omega ∈ κ) (hκδ : κ ∈ δ) (hS : S ∈ Vs δ)
    (hl : ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → app l s ∈ dom s)
    (hcpl : ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → ∀ X, X ∈ app ν s → ∀ F, IsFunc F X (Vs δ) → ∃ d, d ∈ Vs δ ∧ ∃ Y, Y ∈ app ν s ∧ ∀ f, f ∈ Y → f ∈ X ∧ d = app F f)
    (hprj : ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → PrjM (app ν s) (app ν (rst s (app l s))) Γ s)
    (hrel : ∀ s f g, opair s (opair f g) ∈ Γ → f ∈ Z ∧ g ∈ Z)
    (hne : ∀ s, s ∈ FinSeq S → ∀ X, X ∈ app ν s → (∃ f, f ∈ X) ∧ X ⊆ Z)
    (hroot : ∃ g, g ∈ Z ∧ upair g g ∈ app ν ∅)
    (hrk : ∀ x, IsFunc x omega S → ∀ y c, IsFunc y omega (funcs Z c) → (∀ i, i ∈ (omega : V) → i ≠ ∅ → StpT Γ ν l x y i) → ∃ ρ, RkO Γ Z l x ρ) :
    ∃ Y T μ, IsHomSys κ (FinSeq Y) S Y T μ ∧ ∀ x, x ∈ projM T S Y ↔ IsFunc x omega S ∧ ∃ ρ, RkO Γ Z l x ρ := by
  have hδl := hδ.1.1.1
  obtain ⟨θ₀, R, c, c', hθ₀, hc⟩ := exists_mC (Γ := Γ) (Z := Z) hδ
  obtain ⟨Y, hY⟩ : ∃ Y : V, ∀ F, F ∈ Y ↔ IsFunc F Z (succ c) := ⟨funcs Z (succ c), fun F => mem_funcs⟩
  -- the level `V_β` that contains the finite sequences and the index sets of the intersections
  have hFS := FinSeq_mem_Vs hδl hδ.1.2.1 hS
  have hβ₀ := (SetModel.mem_Vs hδl.1).1 hFS
  obtain ⟨β, hβO, hβ, hκβ, hSβ⟩ : ∃ β : V, IsOrd β ∧ β ∈ δ ∧ κ ⊆ β ∧ rk (FinSeq S) ⊆ β :=
    ⟨_, hκ.union (isOrd_rk _), hδl.1.union_mem hκδ hβ₀, fun z hz => mem_union.2 (.inl hz), fun z hz => mem_union.2 (.inr hz)⟩
  -- the length of the ladder
  obtain ⟨σ, hσ, hσ'⟩ := exists_rkB_bound Γ Z l S
  obtain ⟨m, hm, hm', -⟩ := exists_card (FinSeq Y)
  obtain ⟨top, htop, h1⟩ := exists_smallCard_mem ((hσ.union (isOrd_rk (FinSeq Y))).union hm.1)
  have htO := htop.isOrd
  have h2 := (hσ.union (isOrd_rk (FinSeq Y))).mem_of_subset_of_mem htO (fun z hz => mem_union.2 (.inl hz)) h1
  have hσt : σ ⊆ top := htO.1 _ (hσ.mem_of_subset_of_mem htO (fun z hz => mem_union.2 (.inl hz)) h2)
  have hYt : FinSeq Y ∈ Vs top := (SetModel.mem_Vs htO).2 ((isOrd_rk _).mem_of_subset_of_mem htO (fun z hz => mem_union.2 (.inr hz)) h2)
  have hYc : SizeLt (FinSeq Y) top := ⟨m, hm.1.mem_of_subset_of_mem htO (fun z hz => mem_union.2 (.inr hz)) h1, hm'⟩
  -- the model
  obtain ⟨θ, hθ, h3⟩ := exists_isTl hδ.1.smallCard (isOrd_rk (opair (tlt δ ∅ (succ top)) (opair θ₀ (opair ν (opair (FinSeq Y) (opair Y (succ top)))))))
  have hθl := hθ.isLim
  obtain ⟨h4, h5⟩ := mem_of_opair_mem_Vs hθl ((SetModel.mem_Vs hθl.1).2 h3)
  obtain ⟨h6, h5⟩ := mem_of_opair_mem_Vs hθl h5
  obtain ⟨h7, h5⟩ := mem_of_opair_mem_Vs hθl h5
  obtain ⟨h8, h5⟩ := mem_of_opair_mem_Vs hθl h5
  obtain ⟨h9, h10⟩ := mem_of_opair_mem_Vs hθl h5
  have h4 := ord_of_mem_Vs hθl (isOrd_tlt _ _ _) h4
  have h6 := ord_of_mem_Vs hθl hθ₀.isLim.1 h6
  have hsys : MSys (Vs θ) (Vs β) (Vs δ) Γ Z R c c' S ν l Y :=
    ⟨hc.mono hθ.1.isMdl (isLvl_Vs hθl hθ₀.isLim hθ₀.1.omega_mem h6) (hδ.wd hθl hθ.2.1), Vs_mem_Vs hδl hβ,
      fun s hs => Vs_mono (isOrd_rk _) hβO hSβ _ (subset_Vs_rk _ _ hs), h7, hl,
      fun s hs hs0 X hX F _ hF => hcpl s hs hs0 X hX F hF, hprj, hrel, hne, hroot, h9, fun F _ => hY F⟩
  obtain ⟨T, μ, h11, h12⟩ := hsys.exists_homSys (fun x hx y hy => isTrans_mem_Vs hθl hy hx) h8 hκ hω
    (Vs_mono hκ hβO hκβ) (lad_Vs hδ.1 isOrd_empty htO.succ.1 hθl h10 h4) (mem_succ.2 (.inr rfl)) htop hYt hYc
    fun x hx ⟨y, hy, h11⟩ => (hσ' x hx (hrk x hx y (succ c) (hy.isFn.isFunc fun i hi => mem_funcs.2 ((hY _).1 (hy.app_mem hi))) h11)).imp fun ρ h => h.mono hσt
  exact ⟨Y, T, μ, h11, fun x => (h12 x).trans (and_congr_right fun hx => ⟨fun ⟨ρ, h⟩ => ⟨ρ, h.rkO htO⟩, fun h => (hσ' x hx h).imp fun ρ h => h.mono hσt⟩)⟩

end ZFC

end SetModel
