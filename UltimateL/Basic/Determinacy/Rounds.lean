module

public import UltimateL.Basic.Determinacy.Heights

/-!
# One round of the construction of Martin and Steel

* `MC M D Γ Z R c c'`: the constants of the model `M`. There are many elastic sets in `D`, and the heights `c`, `c'` are indiscernible over the level `R`.
* `CplM M U D`: a function in `M` from a set `X ∈ U` to `D` is constant on a set in `U`.
* `PrjM U U' Γ s`: the relation `{⟨f, g⟩ : ⟨s, ⟨f, g⟩⟩ ∈ Γ}` projects `U` to `U'`.
* `round₁`: the first ultrapower of a round. It is the ultrapower of an earlier model `O` by an extender of the present model `M`.
* `round₂`: the second ultrapower of a round. It is the ultrapower of `M` by an extender of the ultrapower of `O`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-! ### The constants -/

/-- The level `D` of `M` has many elastic sets; `R` is a level that contains `D`, `Γ` and `Z`; the heights `c` and `c'` have the same type over `R`, and `c'` is larger. -/
structure MC (M D Γ Z R c c' : V) : Prop where
  mdl : IsMdl M
  wd : WD M D
  lvlR : IsLvl M R
  D_mem : D ∈ R
  Γ_mem : Γ ∈ R
  Z_mem : Z ∈ R
  lvlc : IsLvl M c
  R_mem : R ∈ c
  lvlc' : IsLvl M c'
  mem' : nx₃ M c ∈ c'
  ind : Tp R (nx M c) (nst ![c]) = Tp R (nx M c') (nst ![c'])

theorem mC_iff {M D Γ Z R c c' : V} : MC M D Γ Z R c c' ↔ IsMdl M ∧ WD M D ∧ IsLvl M R ∧ D ∈ R ∧ Γ ∈ R ∧ Z ∈ R ∧ IsLvl M c ∧ R ∈ c ∧ IsLvl M c' ∧ nx₃ M c ∈ c' ∧
    Tp R (nx M c) (nst ![c]) = Tp R (nx M c') (nst ![c']) :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩⟩

theorem nst_one (c : V) : nst ![c] = opair c ∅ := rfl

section

variable {M L : V}

/-- The next level of an element of a level `L` belongs to the next level of `L`. -/
theorem nx_mem_nx {α : V} (hM : IsMdl M) (hL : IsLvl M L) (hα : α ∈ L) : nx M α ∈ nx M L := by
  have h1 := hM.isLvl_nx (hM.trans _ hL.mem _ hα)
  rcases h1.trichotomy hM.trans (hM.isLvl_nx hL.mem) with h | h | h
  · exact h
  · exact (mem_irrefl L (IsMdl.nx_subset hL hα _ (h ▸ hM.mem_nx hL.mem))).elim
  · exact (mem_irrefl L (IsMdl.nx_subset hL hα _ (h1.trans _ h _ (hM.mem_nx hL.mem)))).elim

end

namespace PEmb

variable {j M N : V} (h : PEmb j M M N) (hM : IsMdl M) (hN : IsMdl N)

include h

theorem mem {x : V} (hx : x ∈ M) : app j x ∈ N := h.func.app_mem hx

theorem map_mem {x y : V} (hy : y ∈ M) (hM : IsTrans M) (hxy : x ∈ y) : app j x ∈ app j y := (h.mem_iff (hM _ hy _ hxy) hy).2 hxy

include hM

theorem map_tu {g x D Γ : V} (hg : g ∈ M) (hx : x ∈ M) (hD : D ∈ M) (hΓ : Γ ∈ M) :
    tu g x D Γ ∈ M ∧ app j (tu g x D Γ) = tu (app j g) (app j x) (app j D) (app j Γ) := by
  have h0 : (∅ : V) ∈ M := hM.trans _ h.dom.nat _ empty_mem_omega
  obtain ⟨h1, h2⟩ := h.map_opair hM hΓ h0
  obtain ⟨h3, h4⟩ := h.map_opair hM hD h1
  obtain ⟨h5, h6⟩ := h.map_opair hM hx h3
  obtain ⟨h7, h8⟩ := h.map_opair hM hg h5
  rw [h2, h.map_empty h0] at h4
  rw [h4] at h6
  rw [h6] at h8
  exact ⟨h7, h8⟩

include hN

theorem map_nx₂ {α : V} (hα : α ∈ M) : app j (nx₂ M α) = nx₂ N (app j α) := by
  rw [nx₂, h.map_nx hM hN (hM.nx_mem hα), h.map_nx hM hN hα, nx₂]

theorem map_nx₃ {α : V} (hα : α ∈ M) : app j (nx₃ M α) = nx₃ N (app j α) := by
  rw [nx₃, h.map_nx hM hN (isLvl_nx₂ hM hα).mem, h.map_nx₂ hM hN hα, nx₃]

omit hN in
theorem map_hgt {D Γ g α : V} (h1 : Hgt M D Γ g α) : Hgt N (app j D) (app j Γ) (app j g) (app j α) :=
  ⟨h.lvl _ h1.1.mem h1.1, h.map_mem h1.1.mem hM.trans h1.2.1, h.map_mem h1.1.mem hM.trans h1.2.2.1, h.map_mem h1.1.mem hM.trans h1.2.2.2⟩

end PEmb

namespace MC

variable {M D Γ Z R c c' : V} (h : MC M D Γ Z R c c')

include h

theorem gl : GL M D := h.wd.1

theorem D_mem_c : D ∈ c := h.lvlc.trans _ h.R_mem _ h.D_mem

theorem Γ_mem_c : Γ ∈ c := h.lvlc.trans _ h.R_mem _ h.Γ_mem

theorem Z_mem_c : Z ∈ c := h.lvlc.trans _ h.R_mem _ h.Z_mem

theorem c_mem_c' : c ∈ c' :=
  have h0 := h.lvlc.mem
  h.lvlc'.trans _ h.mem' _ (nx₂_sub_nx₃ h.mdl h0 _ (nx_sub_nx₂ h.mdl h0 _ (h.mdl.mem_nx h0)))

theorem hgt {g : V} (hg : g ∈ c) : Hgt M D Γ g c := ⟨h.lvlc, h.D_mem_c, h.Γ_mem_c, hg⟩

theorem hgt' {g : V} (hg : g ∈ c) : Hgt M D Γ g c' :=
  have h1 := h.lvlc'.trans _ h.c_mem_c'
  ⟨h.lvlc', h1 _ h.D_mem_c, h1 _ h.Γ_mem_c, h1 _ hg⟩

/-- Elementary maps with cofinal range preserve the constants. -/
theorem map {j N : V} (hj : PEmb j M M N) (hc : Cofin j M N) (hN : IsMdl N) : MC N (app j D) (app j Γ) (app j Z) (app j R) (app j c) (app j c') := by
  have hM := h.mdl
  have hR := h.lvlR.mem
  have hcM := h.lvlc.mem
  have hc'M := h.lvlc'.mem
  have hR1 := (hj.lvl R hR h.lvlR)
  have key : ∀ {b : V}, IsLvl M b → R ⊆ b → app j (Tp R (nx M b) (nst ![b])) = Tp (app j R) (nx N (app j b)) (nst ![app j b]) := fun {b} hb hRb => by
    have hbM := hb.mem
    have h1 := hM.isLvl_nx hbM
    have h2 : R ⊆ nx M b := fun x hx => nx_sub hM hb _ (hRb _ hx)
    have h3 : nst ![b] ∈ nx M b := h1.opair_mem (hM.mem_nx hbM) h1.empty_mem
    have h0 : (∅ : V) ∈ M := hM.trans _ h1.mem _ h1.empty_mem
    rw [hj.map_Tp hM hN.trans h1 h2 hR h3 (Tp_mem hM h1 h2 hR h3), hj.map_nx hM hN hbM, nst_one, (hj.map_opair hM hbM h0).2, hj.map_empty h0, nst_one]
  refine ⟨hN, h.wd.map hj hc hM hN, hR1, hj.map_mem hR hM.trans h.D_mem, hj.map_mem hR hM.trans h.Γ_mem, hj.map_mem hR hM.trans h.Z_mem, hj.lvl c hcM h.lvlc,
    hj.map_mem hcM hM.trans h.R_mem, hj.lvl c' hc'M h.lvlc', ?_, ?_⟩
  · rw [← hj.map_nx₃ hM hN hcM]; exact hj.map_mem hc'M hM.trans h.mem'
  · rw [← key h.lvlc (h.lvlc.trans _ h.R_mem), h.ind, key h.lvlc' (h.lvlc'.trans _ (h.lvlc'.trans _ h.c_mem_c' _ h.R_mem))]

end MC

/-! ### Measures -/

/-- A function in `M` from a set in `U` to `D` is constant on a set in `U`. -/
def CplM (M U D : V) : Prop := ∀ X, X ∈ U → ∀ F, F ∈ M → IsFunc F X D → ∃ d, d ∈ D ∧ ∃ Y, Y ∈ U ∧ ∀ f, f ∈ Y → f ∈ X ∧ d = app F f

theorem D0.cplM {f₀ f₁ f₂ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) : D0 fun A c => CplM (f₀ A c) (f₁ A c) (f₂ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂
  simp only [h₀, h₁, h₂, SetModel.CplM]
  prove_dl

/-- For `X ∈ U'` the set of the `f` that are related to an element of `X` includes a set in `U`. -/
def PrjM (U U' Γ s : V) : Prop := ∀ X, X ∈ U' → ∃ Y, Y ∈ U ∧ ∀ f, f ∈ Y → ∃ g, g ∈ X ∧ GmW Γ s f g

theorem D0.prjM {f₀ f₁ f₂ f₃ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) :
    D0 fun A c => PrjM (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) := by
  obtain ⟨i₀, h₀⟩ := h₀; obtain ⟨i₁, h₁⟩ := h₁; obtain ⟨i₂, h₂⟩ := h₂; obtain ⟨i₃, h₃⟩ := h₃
  simp only [h₀, h₁, h₂, h₃, SetModel.PrjM]
  prove_dl

theorem CplM.map {j M N U D : V} (h : CplM M U D) (hj : PEmb j M M N) (hc : Cofin j M N) (hM : IsMdl M) (hU : U ∈ M) (hD : D ∈ M) :
    CplM N (app j U) (app j D) := fun X hX F hF hF' => by
  obtain ⟨Q, hQ, hFQ⟩ := hc F hF
  have h1 := (hj.d0 (p := fun _ c => CplM (c 0) (c 1) (c 2)) (.cplM ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![Q, U, D])
    (forall_vecCons hQ.mem (forall_vecCons hU (forall_vecCons hD forall_vecEmpty)))).2 fun X hX F hF => h X hX F (hM.trans _ hQ.mem _ hF)
  exact h1 X hX F hFQ hF'

theorem PrjM.map {j M N U U' Γ s : V} (h : PrjM U U' Γ s) (hj : PEmb j M M N) (hU : U ∈ M) (hU' : U' ∈ M) (hΓ : Γ ∈ M) (hs : s ∈ M) :
    PrjM (app j U) (app j U') (app j Γ) (app j s) :=
  (hj.d0 (p := fun _ c => PrjM (c 0) (c 1) (c 2) (c 3)) (.prjM ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![U, U', Γ, s])
    (forall_vecCons hU (forall_vecCons hU' (forall_vecCons hΓ (forall_vecCons hs forall_vecEmpty))))).2 h

/-- Elements of `D` that are chosen for the elements of a set in `U` can be chosen constant on a set in `U`. -/
theorem CplM.exists_const {M U D X : V} (h : CplM M U D) (hM : IsMdl M) (hD : D ∈ M) (hXM : X ∈ M) (hX : X ∈ U) {k : ℕ}
    {P : ∀ A : ZModel.{u}, (Fin (k + 2) → A) → Prop} (hP : D0 P) {c : Fin k → V} (hc : ∀ i, c i ∈ M)
    (h1 : ∀ f, f ∈ X → ∃ y, y ∈ D ∧ P ⟨V⟩ (Fin.snoc (Fin.snoc c f : Fin (k + 1) → V) y)) :
    ∃ y, y ∈ D ∧ ∃ Y, Y ∈ U ∧ ∀ f, f ∈ Y → f ∈ X ∧ P ⟨V⟩ (Fin.snoc (Fin.snoc c f : Fin (k + 1) → V) y) := by
  obtain ⟨F, hF, hF1, hF2⟩ := hM.exists_fun hP hc hXM hD h1
  obtain ⟨d, hd, Y, hY, h2⟩ := h X hX F hF hF1
  exact ⟨d, hd, Y, hY, fun f hf => ⟨(h2 f hf).1, (h2 f hf).2 ▸ hF2 f (h2 f hf).1⟩⟩

/-! ### The choice of elastic sets -/

theorem mem_of_rel {α Γ s f g : V} (hα : IsTrans α) (hΓ : Γ ∈ α) (h : opair s (opair f g) ∈ Γ) : s ∈ α ∧ f ∈ α ∧ g ∈ α := by
  have key : ∀ {x y : V}, opair x y ∈ α → x ∈ α ∧ y ∈ α := fun {x y} h => by
    have h1 := hα _ h (upair x y) (by simp [opair])
    exact ⟨hα _ h1 _ (by simp), hα _ h1 _ (by simp)⟩
  obtain ⟨h1, h2⟩ := key (hα _ hΓ _ h)
  exact ⟨h1, key h2⟩

/-- `T ∋ G` is elastic for `⟨f, ∅, D, Γ⟩` in `α`, and `u` is the type of `⟨f, α, D, Γ⟩` in the next level over `T' ∋ T`. -/
def Sel (M D Γ G α f T T' u : V) : Prop := G ∈ T ∧ T ∈ T' ∧ GL D T ∧ GL D T' ∧ Elastic D T α (tu f ∅ D Γ) ∧ u = Tp T' (nx M α) (tu f α D Γ)

/-- The bounded form of `Sel`, for `α = F(g)` and some `g ∈ X` that is related to `f`. -/
def SelW (o W L D Γ X F s G f y : V) : Prop := ∃ g, g ∈ X ∧ GmW Γ s f g ∧ ∃ α, α ∈ L ∧ α = app F g ∧ ∃ T, T ∈ D ∧ ∃ T', T' ∈ D ∧ ∃ u, u ∈ D ∧
  ∃ p, p ∈ D ∧ p = opair T' u ∧ y = opair T p ∧ G ∈ T ∧ T ∈ T' ∧ GlW o W D T ∧ GlW o W D T' ∧ Ela₀W o W L D Γ T f α ∧
    ∃ b, b ∈ L ∧ NxW o W L α b ∧ TypW o W L D Γ T' b f α u

theorem WD.exists_gl {M D K : V} (h : WD M D) (hM : IsMdl M) (hK : K ∈ D) : ∃ C, GL D C ∧ K ∈ C := by
  have h1 := hM.isLvl_nx h.1.1.mem
  obtain ⟨C, hC, hC'⟩ := h.2 _ h1 (hM.mem_nx h.1.1.mem) ∅ h1.empty_mem K hK
  exact ⟨C, hC'.2.1, hC⟩

/-- For almost all `f`, one pair `T ∈ T'` and one type can be chosen. -/
theorem exists_sel {M D Γ U U' s X F G : V} (hM : IsMdl M) (hwd : WD M D) (hU : CplM M U D) (hP : PrjM U U' Γ s) (hUM : U ∈ M) (hX : X ∈ U') (hXM : X ∈ M)
    (hFM : F ∈ M) (hsM : s ∈ M) (hΓM : Γ ∈ M) (hF : ∀ g, g ∈ X → IsLvl M (app F g) ∧ D ∈ app F g ∧ Γ ∈ app F g) (hG : G ∈ D) :
    ∃ T T' u Y, Y ∈ U ∧ T' ∈ D ∧ u ∈ D ∧ ∀ f, f ∈ Y → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ Γ ∧ Sel M D Γ G (app F g) f T T' u := by
  obtain ⟨Y₁, hY₁, h1⟩ := hP X hX
  have hD := hwd.1
  have hDM := hD.1.mem
  obtain ⟨L₀, hL₀, hDL, h2⟩ := hM.exists_lvl ![Γ, X, F, s, G] (forall_vecCons hΓM (forall_vecCons hXM (forall_vecCons hFM (forall_vecCons hsM
    (forall_vecCons (hM.trans _ hDM _ hG) forall_vecEmpty))))) D hDM
  have hΓL : Γ ∈ L₀ := h2 0
  have hXL : X ∈ L₀ := h2 1
  have hFL : F ∈ L₀ := h2 2
  have hsL : s ∈ L₀ := h2 3
  have hGL : G ∈ L₀ := h2 4
  have hL := hM.isLvl_nx hL₀.mem
  have hsub := nx_sub hM hL₀
  have hα : ∀ g, g ∈ X → app F g ∈ L₀ := fun g hg => hL₀.app_mem hFL (hL₀.trans _ hXL _ hg)
  have key : ∀ {f g T T' u}, g ∈ X → opair s (opair f g) ∈ Γ → T' ∈ D → ((Ela₀W omega (Vs omega) (nx M L₀) D Γ T f (app F g) ↔ Elastic D T (app F g) (tu f ∅ D Γ)) ∧
      (TypW omega (Vs omega) (nx M L₀) D Γ T' (nx M (app F g)) f (app F g) u ↔ u = Tp T' (nx M (app F g)) (tu f (app F g) D Γ))) := fun {f g T T' u} hg hfg hT' => by
    obtain ⟨h3, h4, h5⟩ := hF g hg
    have h6 := (mem_of_rel h3.trans h5 hfg).2.1
    have h7 := nx_sub hM h3
    exact ⟨ela₀W_iff hM hL hD ⟨h3, h4, h5, h6⟩ (hsub _ (hα g hg)), typW_iff hM hL (hM.isLvl_nx h3.mem) (nx_mem_nx hM hL₀ (hα g hg)) (fun x hx => h7 _ (h3.trans _
      (h3.trans _ h4 _ hT') _ hx)) (h7 _ h6) (hM.mem_nx h3.mem) (h7 _ h4) (h7 _ h5)⟩
  obtain ⟨y, hy, Y₂, hY₂, h3⟩ := hU.exists_const hM hDM (hM.trans _ hUM _ hY₁) hY₁
    (P := fun _ c => SelW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10)) (by simp only [SelW]; prove_dl)
    (c := ![omega, Vs omega, nx M L₀, D, Γ, X, F, s, G]) (forall_vecCons (hM.trans _ hL.mem _ hL.nat) (forall_vecCons (hM.trans _ hL.mem _ hL.codes)
      (forall_vecCons hL.mem (forall_vecCons hDM (forall_vecCons hΓM (forall_vecCons hXM (forall_vecCons hFM (forall_vecCons hsM (forall_vecCons (hM.trans _ hDM _ hG)
        forall_vecEmpty))))))))) fun f hf => by
      obtain ⟨g, hg, h4⟩ := h1 f hf
      have hfg := gmW_iff.1 h4
      obtain ⟨h5, h6, h7⟩ := hF g hg
      have hfα := (mem_of_rel h5.trans h7 hfg).2.1
      obtain ⟨T, hT, hT'⟩ := hwd.2 _ h5 h6 (tu f ∅ D Γ) (h5.tu_mem hfα h5.empty_mem h6 h7) G hG
      obtain ⟨T', hTT', hT'T⟩ := hwd.exists_gl hM hT'.1
      have h8 : IsLvl M (nx M (app F g)) := hM.isLvl_nx h5.mem
      have h9 := nx_sub hM h5
      have huD : Tp T' (nx M (app F g)) (tu f (app F g) D Γ) ∈ D := hD.1.full _ hTT'.1.mem _ (Tp_mem hM h8 (fun x hx => h9 _ (h5.trans _ (h5.trans _ h6 _ hTT'.1.mem) _ hx))
        (hM.trans _ hDM _ hTT'.1.mem) (h8.tu_mem (h9 _ hfα) (hM.mem_nx h5.mem) (h9 _ h6) (h9 _ h7))) (Tp_subset _ _ _)
      have hp := hD.1.opair_mem hTT'.1.mem huD
      refine ⟨opair T (opair T' (Tp T' (nx M (app F g)) (tu f (app F g) D Γ))), hD.1.opair_mem hT'.1 hp, ?_⟩
      exact ⟨g, hg, h4, _, hsub _ (hα g hg), rfl, T, hT'.1, T', hTT'.1.mem, _, huD, _, hp, rfl, rfl, hT, hT'T, hT'.2.1.glW, hTT'.glW, (key (u := ∅) hg hfg hTT'.1.mem).1.2 hT', _,
        nx_mem_nx hM hL₀ (hα g hg), (nxW_iff_nx hM hL (hsub _ (hα g hg)) (nx_mem_nx hM hL₀ (hα g hg))).2 rfl, (key (T := T) hg hfg hTT'.1.mem).2.2 rfl⟩
  have h4 : ∀ f, f ∈ Y₂ → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ Γ ∧ ∃ T T' u, y = opair T (opair T' u) ∧ T' ∈ D ∧ u ∈ D ∧ Sel M D Γ G (app F g) f T T' u := fun f hf => by
    obtain ⟨-, h5⟩ := h3 f hf
    change SelW omega (Vs omega) (nx M L₀) D Γ X F s G f y at h5
    obtain ⟨g, hg, h6, _, -, rfl, T, -, T', hT', u, hu, _, -, rfl, rfl, h7, h8, h9, h10, h11, b, hb, h12, h13⟩ := h5
    have hfg := gmW_iff.1 h6
    obtain rfl := (nxW_iff_nx hM hL (hsub _ (hα g hg)) hb).1 h12
    exact ⟨g, hg, hfg, T, T', u, rfl, hT', hu, h7, h8, (glW_iff hD.1.trans hD.2).1 h9, (glW_iff hD.1.trans hD.2).1 h10, (key (u := u) hg hfg hT').1.1 h11, (key (T := T) hg hfg hT').2.1 h13⟩
  by_cases h5 : ∃ f, f ∈ Y₂
  · obtain ⟨f₀, hf₀⟩ := h5
    obtain ⟨_, -, -, T, T', u, rfl, hT', hu, -⟩ := h4 f₀ hf₀
    refine ⟨T, T', u, Y₂, hY₂, hT', hu, fun f hf => ?_⟩
    obtain ⟨g, hg, h6, T₁, T₁', u₁, h7, -, -, h8⟩ := h4 f hf
    obtain ⟨rfl, h9⟩ := opair_inj.1 h7
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h9
    exact ⟨g, hg, h6, h8⟩
  · exact ⟨∅, ∅, ∅, Y₂, hY₂, hD.1.empty_mem, hD.1.empty_mem, fun f hf => (h5 ⟨f, hf⟩).elim⟩

/-! ### The relation of the second ultrapower -/

/-- The bounded form of the relation between the type of `⟨f, ∅, D, Γ⟩` in `F(g)` over `T` and the set `t`, for a `g ∈ X` that is related to `f`. -/
def LowerW (o W L D Γ T X F s f t : V) : Prop := ∃ g, g ∈ X ∧ GmW Γ s f g ∧ ∃ α, α ∈ L ∧ α = app F g ∧ HgtW o W L D Γ f α ∧ ∃ e, e ∈ L ∧ (∀ z, z ∉ e) ∧ TypW o W L D Γ T α f e t

theorem lowerW_iff {M L D Γ T X F s f t : V} (hM : IsMdl M) (hL : IsLvl M L) (hF : F ∈ L) (hX : X ∈ L) (hT : T ∈ D) : LowerW omega (Vs omega) L D Γ T X F s f t ↔
    ∃ g, g ∈ X ∧ opair s (opair f g) ∈ Γ ∧ Hgt M D Γ f (app F g) ∧ t = Tp T (app F g) (tu f ∅ D Γ) := by
  have h0 : ∀ {g}, g ∈ X → app F g ∈ L := fun hg => hL.app_mem hF (hL.trans _ hX _ hg)
  constructor
  · rintro ⟨g, hg, h1, _, -, rfl, h2, h3⟩
    have h2 := ((hgtW_iff hM hL).1 h2).2
    refine ⟨g, hg, gmW_iff.1 h1, h2, ?_⟩
    exact (typW_iff hM hL h2.1 (h0 hg) (h2.1.trans _ (h2.1.trans _ h2.2.1 _ hT)) h2.2.2.2 h2.1.empty_mem h2.2.1 h2.2.2.1).1 ((exists_empty_iff hL.empty_mem).1 h3)
  · rintro ⟨g, hg, h1, h2, h3⟩
    refine ⟨g, hg, gmW_iff.2 h1, _, h0 hg, rfl, (hgtW_iff hM hL).2 ⟨h0 hg, h2⟩, (exists_empty_iff hL.empty_mem).2 ?_⟩
    exact (typW_iff hM hL h2.1 (h0 hg) (h2.1.trans _ (h2.1.trans _ h2.2.1 _ hT)) h2.2.2.2 h2.1.empty_mem h2.2.1 h2.2.2.1).2 h3

/-- Elementary maps preserve the relation of `lowerW_iff` for the elements of a set. -/
theorem map_lower {i M N D Γ T X F s t Y : V} (hi : PEmb i M M N) (hM : IsMdl M) (hN : IsMdl N) (hD : D ∈ M) (hΓ : Γ ∈ M) (hT : T ∈ D) (hX : X ∈ M) (hF : F ∈ M) (hs : s ∈ M)
    (ht : t ∈ M) (hY : Y ∈ M) (h : ∀ f, f ∈ Y → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ Γ ∧ Hgt M D Γ f (app F g) ∧ t = Tp T (app F g) (tu f ∅ D Γ)) :
    ∀ f, f ∈ app i Y → ∃ g, g ∈ app i X ∧ opair (app i s) (opair f g) ∈ app i Γ ∧ Hgt N (app i D) (app i Γ) f (app (app i F) g) ∧
      app i t = Tp (app i T) (app (app i F) g) (tu f ∅ (app i D) (app i Γ)) := by
  obtain ⟨L, hL, hL', h1⟩ := hi.exists_lvl (c := ![D, Γ, X, F]) (forall_vecCons hD (forall_vecCons hΓ (forall_vecCons hX (forall_vecCons hF forall_vecEmpty))))
  have hTM := hM.trans _ hD _ hT
  have h2 := (hi.d0 (p := fun _ c => ∀ f, f ∈ c 10 → LowerW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) f (c 9)) (by simp only [LowerW]; prove_dl)
    (c := ![omega, Vs omega, L, D, Γ, T, X, F, s, t, Y]) (forall_vecCons hi.dom.nat (forall_vecCons hi.dom.codes (forall_vecCons hL (forall_vecCons hD (forall_vecCons hΓ
      (forall_vecCons hTM (forall_vecCons hX (forall_vecCons hF (forall_vecCons hs (forall_vecCons ht (forall_vecCons hY forall_vecEmpty)))))))))))).2
        fun f hf => (lowerW_iff hM hL' (h1 3) (h1 2) hT).2 (h f hf)
  change ∀ f, f ∈ app i Y → LowerW (app i omega) (app i (Vs omega)) (app i L) (app i D) (app i Γ) (app i T) (app i X) (app i F) (app i s) f (app i t) at h2
  rw [hi.nat, hi.codes] at h2
  have hiL := hi.lvl L hL hL'
  exact fun f hf => (lowerW_iff hN hiL (hi.map_mem hL hM.trans (h1 3)) (hi.map_mem hL hM.trans (h1 2)) (hi.map_mem hD hM.trans hT)).1 (h2 f hf)

end ZF

section ZFC

variable [IsZFC V]

/-! ### The first ultrapower -/

/-- **The first ultrapower of a round.** The model `O` belongs to the record `(K, K', g)` of an earlier round, and `F` is the function of this round in the present model
`M`. An extender of `M` stretches the types over `K`, and `O` is replaced by its ultrapower `N`, which contains a `g'` that is related to the image of `g` and
that has the type of almost all `f`. -/
theorem round₁ {O M D D' Γ Γ' Z' R' c c' U U' s X F G K K' g w : V} (hO : MC O D' Γ' Z' R' c c') (hM : IsMdl M) (hwd : WD M D) (hU : CplM M U D) (hUne : ∀ Y, Y ∈ U → ∃ f, f ∈ Y)
    (hP : PrjM U U' Γ s) (hUM : U ∈ M) (hX : X ∈ U') (hXM : X ∈ M) (hFM : F ∈ M) (hΓM : Γ ∈ M) (hG : G ∈ D) (hK'G : K' ∈ G) (hKK' : K ∈ K') (hs : s ∈ K) (hK' : GL D K')
    (hKD' : K' ∈ D') (hKe : Elastic D' K (nx₂ O c) (tu g c D' Γ')) (hgc : g ∈ c) (hag : AgP O M K') (hw : Ty O D' Γ' K' g c w)
    (hF : ∀ f, f ∈ X → Ty M D Γ K' f (app F f) w) :
    ∃ T T' u Y H C W E, Y ∈ U ∧ (∀ f, f ∈ Y → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ Γ ∧ Sel M D Γ G (app F g) f T T' u) ∧ GL D T ∧ T ∈ T' ∧ G ∈ T ∧ GL D T' ∧ T' ∈ H ∧ GL D H ∧ H ∈ C ∧
      StrCtx O M D W E K C ∧ ∀ N v, IsUlt E (power K ∩ D) K C O N v → ∃ g', opair s (opair g' (app (ultEmb O K v) g)) ∈ app (ultEmb O K v) Γ' ∧
        u = Tp T' (nx N (app (ultEmb O K v) c)) (tu g' (app (ultEmb O K v) c) (app (ultEmb O K v) D') (app (ultEmb O K v) Γ')) := by
  have hD := hwd.1
  have hDM := hD.1.mem
  obtain ⟨T, T', u, Y, hY, hT'D, huD, h1⟩ := exists_sel hM hwd hU hP hUM hX hXM hFM (hM.trans _ hDM _ (hD.1.trans _ hK'.1.mem _ (hK'.1.trans _ hKK' _ hs))) hΓM
    (fun g hg => ⟨(hF g hg).1.1, (hF g hg).1.2.1, (hF g hg).1.2.2.1⟩) hG
  obtain ⟨f, hf⟩ := hUne Y hY
  obtain ⟨g₁, hg₁, hfg, hS⟩ := h1 f hf
  have hF₁ := hF g₁ hg₁
  obtain ⟨hGT, hTT', hT, hT', hTe, hu⟩ := hS
  obtain ⟨H, hH, hT'H⟩ := hwd.exists_gl hM hT'D
  obtain ⟨C, hC, hHC⟩ := hwd.exists_gl hM hH.1.mem
  obtain ⟨W, hW, hCW⟩ := hwd.exists_gl hM hC.1.mem
  have hTH := hH.1.trans _ hT'H _ hTT'
  have hGH := hH.1.trans _ hTH _ hGT
  have hK'H := hH.1.trans _ hGH _ hK'G
  have hKH := hH.1.trans _ hK'H _ hKK'
  have hKC := hC.1.trans _ hHC _ hKH
  obtain ⟨h2, h3⟩ := Ty.elastic_iff hM hO.mdl hD hO.gl hK'.1 hKD' hKK' hF₁ hw
  have h4 := h2.2 hKe
  obtain ⟨E, hE, hE'⟩ := h4.strCtx hO.mdl hM hD hC hKC hW.1 hCW (hag.mono hO.mdl.trans hM.trans hK'.1.trans hKK')
  refine ⟨T, T', u, Y, H, C, W, E, hY, h1, hT, hTT', hGT, hT', hT'H, hH, hHC, hE, fun N v hN => ?_⟩
  have hi := hE.pEmb hN
  have hNM := hE.isMdl hN
  have hcO := hO.lvlc.mem
  have hcO' := isLvl_nx₂ hO.mdl hcO
  have hs' : ∀ {x}, x ∈ c → x ∈ nx₂ O c := fun hx => nx_sub_nx₂ hO.mdl hcO _ (nx_sub hO.mdl hO.lvlc _ hx)
  have h5 := hE.tp_eq hN hE' hcO' (fun x hx => hs' (hO.lvlc.trans _ (hO.lvlc.trans _ hO.D_mem_c _ hKe.1) _ hx))
    (hcO'.tu_mem (hs' hgc) (nx_sub_nx₂ hO.mdl hcO _ (hO.mdl.mem_nx hcO)) (hs' hO.D_mem_c) (hs' hO.Γ_mem_c)) h3.symm
  have h6 : ∀ {x}, x ∈ c → x ∈ O := fun hx => hO.mdl.trans _ hcO _ hx
  rw [hi.map_nx₂ hO.mdl hNM hcO, (hi.map_tu hO.mdl (h6 hgc) hcO (h6 hO.D_mem_c) (h6 hO.Γ_mem_c)).2] at h5
  have hD'' := hi.map_GL hO.mdl hNM hO.gl
  have hCD : C ⊆ app (ultEmb O K v) D' := fun x hx => hD''.1.trans _ (hi.map_mem (h6 hO.D_mem_c) hO.mdl.trans hKe.1) _ (hE.sub_app hN x hx)
  exact (Hgt.new_iff hM hNM hH.1 (hCD _ hHC) hF₁.1 (hi.map_hgt hO.mdl (hO.hgt hgc)) (Tp_eq_of_subset (hC.1.trans _ hHC) h5.symm) hT'H
    (hH.1.trans _ hKH _ hs) (hH.1.full _ hT'H _ huD (hu ▸ Tp_subset _ _ _))).1 ⟨f, hfg, hu⟩

/-! ### The second ultrapower -/

/-- **The second ultrapower of a round.** The model `O` is the ultrapower of the first half, and it contains a `g'` that has the type of almost all `f` in `M`. An extender of
`O` stretches the types over `T`, and `M` is replaced by its ultrapower `N`, which contains the function `F'` of the round. -/
theorem round₂ {O M D D' Γ Γ' Z Z' R' c c' cM s X F G Y H T T' u g : V} (hO : MC O D' Γ' Z' R' c c') (hM : IsMdl M) (hD : GL M D) (hYM : Y ∈ M) (hYZ : Y ⊆ Z) (hZM : Z ∈ M)
    (hX : X ∈ M) (hFM : F ∈ M) (hsM : s ∈ M) (hΓM : Γ ∈ M) (hY : ∃ f, f ∈ Y) (hcM : IsLvl M cM) (hF : ∀ g, g ∈ X → app F g ⊆ cM)
    (h1 : ∀ f, f ∈ Y → ∃ g, g ∈ X ∧ opair s (opair f g) ∈ Γ ∧ IsLvl M (app F g) ∧ D ∈ app F g ∧ Γ ∈ app F g ∧ Sel M D Γ G (app F g) f T T' u)
    (hT' : T' ∈ H) (hH : GL D H) (hHO : H ∈ D') (hag : AgP M O H) (hgR : g ∈ R') (hu : u = Tp T' (nx O c) (tu g c D' Γ')) :
    ∃ K K' w G' C W E, Elastic D' K (nx₂ O c) (tu g c D' Γ') ∧ H ∈ K ∧ K ∈ K' ∧ GL D' K' ∧ Ty O D' Γ' K' g c w ∧ K' ∈ G' ∧ w ∈ G' ∧ GL D' G' ∧ G' ∈ C ∧ StrCtx M O D' W E T C ∧
      ∀ N v, IsUlt E (power T ∩ D') T C M N v → ∃ F', F' ∈ N ∧ IsFunc F' (app (ultEmb M T v) Z) (app (ultEmb M T v) cM) ∧
        ∀ f, f ∈ app (ultEmb M T v) Y → Ty N (app (ultEmb M T v) D) (app (ultEmb M T v) Γ) K' f (app F' f) w ∧
          ∃ g, g ∈ app (ultEmb M T v) X ∧ opair (app (ultEmb M T v) s) (opair f g) ∈ app (ultEmb M T v) Γ ∧ app F' f ∈ app (app (ultEmb M T v) F) g := by
  have hOM := hO.mdl
  have hD' := hO.gl
  have hDM := hD.1.mem
  have hcO := hO.lvlc.mem
  have hc2 := isLvl_nx₂ hOM hcO
  have hsub : ∀ {x}, x ∈ c → x ∈ nx₂ O c := fun hx => nx_sub_nx₂ hOM hcO _ (nx_sub hOM hO.lvlc _ hx)
  have hgc := hO.lvlc.trans _ hO.R_mem _ hgR
  have hR'c' := hO.lvlc'.trans _ hO.c_mem_c' _ hO.R_mem
  have hT'D' := hD'.1.trans _ hHO _ hT'
  have hTs : T ∈ T' ∧ GL D T ∧ GL D T' ∧ T ∈ D' := by
    obtain ⟨f, hf⟩ := hY
    obtain ⟨_, -, -, -, -, -, -, hTT', hT, hT'', -⟩ := h1 f hf
    exact ⟨hTT', hT, hT'', hD'.1.trans _ hT'D' _ hTT'⟩
  obtain ⟨hTT', hT, hT'', hTD'⟩ := hTs
  -- the types over `T`
  let t : V := Tp T c' (tu g ∅ D' Γ')
  have hind := fun {T : V} (hT : T ∈ D') => indisc_iff (T := T) hOM hD' hO.lvlR (hO.hgt hgc) (hO.hgt' hgc) hO.ind hO.R_mem hR'c' hO.D_mem hO.Γ_mem hgR hT
  have h2 : ∀ f, f ∈ Y → ∃ g', g' ∈ X ∧ opair s (opair f g') ∈ Γ ∧ Hgt M D Γ f (app F g') ∧ t = Tp T (app F g') (tu f ∅ D Γ) ∧ Elastic D' T c' (tu g ∅ D' Γ') := fun f hf => by
    obtain ⟨g', hg', hfg, h3, h4, h5, -, -, -, -, h6, h7⟩ := h1 f hf
    have h8 : Hgt M D Γ f (app F g') := ⟨h3, h4, h5, (mem_of_rel h3.trans h5 hfg).2.1⟩
    obtain ⟨h9, h10⟩ := Hgt.elastic₀_iff hM hOM hD hD' hT''.1 hT'D' h8 (hO.hgt hgc) (h7.symm.trans hu) hTT'
    exact ⟨g', hg', hfg, h8, ((h10.trans (hind hTD').2).symm : _), (hind hTD').1.1 (h9.1 h6)⟩
  obtain ⟨f₀, hf₀⟩ := hY
  obtain ⟨g₀, -, -, h3, h4, hTe⟩ := h2 f₀ hf₀
  have htM : t ∈ M := h4 ▸ Tp_mem hM h3.1 (h3.1.trans _ (h3.1.trans _ h3.2.1 _ hT.1.mem)) (hM.trans _ hDM _ hT.1.mem) (h3.1.tu_mem h3.2.2.2 h3.1.empty_mem h3.2.1 h3.2.2.1)
  -- the choice of the new elastic set
  have ha := hc2.tu_mem (hsub hgc) (nx_sub_nx₂ hOM hcO _ (hOM.mem_nx hcO)) (hsub hO.D_mem_c) (hsub hO.Γ_mem_c)
  obtain ⟨K, hHK, hK⟩ := hO.wd.2 _ hc2 (hsub hO.D_mem_c) _ ha H hHO
  obtain ⟨K', hK', hKK'⟩ := hO.wd.exists_gl hOM hK.1
  obtain ⟨G', hG', hK'G⟩ := hO.wd.exists_gl hOM hK'.1.mem
  obtain ⟨C, hC, hGC⟩ := hO.wd.exists_gl hOM hG'.1.mem
  obtain ⟨W, hW, hCW⟩ := hO.wd.exists_gl hOM hC.1.mem
  let w : V := Tp K' (nx₃ O c) (tu g c D' Γ')
  have hTy : Ty O D' Γ' K' g c w := ⟨hO.hgt hgc, rfl⟩
  have hc3 := isLvl_nx₃ hOM hcO
  have hsub3 := nx₂_sub_nx₃ hOM hcO
  have hwO : w ∈ O := Tp_mem hOM hc3 (fun x hx => hsub3 _ (hsub (hO.lvlc.trans _ (hO.lvlc.trans _ hO.D_mem_c _ hK'.1.mem) _ hx))) (hOM.trans _ hD'.1.mem _ hK'.1.mem) (hsub3 _ ha)
  have hwG : w ∈ G' := hG'.1.full _ hK'G _ (hD'.1.full _ hK'.1.mem _ hwO (Tp_subset _ _ _)) (Tp_subset _ _ _)
  have hTH := hH.1.trans _ hT' _ hTT'
  have hTC : T ∈ C := hC.1.trans _ hGC _ (hG'.1.trans _ hK'G _ (hK'.1.trans _ hKK' _ (hK.2.1.1.trans _ hHK _ hTH)))
  obtain ⟨E, hE, hE'⟩ := hTe.strCtx hM hOM hD' hC hTC hW.1 hCW (hag.mono hM.trans hOM.trans hH.1.trans hTH)
  refine ⟨K, K', w, G', C, W, E, hK, hHK, hKK', hK', hTy, hK'G, hwG, hG', hGC, hE, fun N v hN => ?_⟩
  have hi := hE.pEmb hN
  have hNM := hE.isMdl hN
  have h5 := map_lower hi hM hNM hDM hΓM hT.1.mem hX hFM hsM htM hYM fun f hf => let ⟨g', h1, h2, h3, h4, _⟩ := h2 f hf; ⟨g', h1, h2, h3, h4⟩
  have hiD := hi.map_GL hM hNM hD
  have hGi : G' ∈ app (ultEmb M T v) D := hiD.1.trans _ (hi.map_mem hDM hM.trans hT.1.mem) _ (hE.sub_app hN _ hGC)
  have hK'i := hiD.1.trans _ hGi _ hK'G
  have htP : t ∈ power T ∩ D' := (hE.ultCtx.mem_P _).2 ⟨htM, Tp_subset _ _ _⟩
  have h6 : ∀ f, f ∈ app (ultEmb M T v) Y → ∃ g', g' ∈ app (ultEmb M T v) X ∧ opair (app (ultEmb M T v) s) (opair f g') ∈ app (ultEmb M T v) Γ ∧
      IsTrans (app (app (ultEmb M T v) F) g') ∧ ∃ β, nx₃ N β ∈ app (app (ultEmb M T v) F) g' ∧ Ty N (app (ultEmb M T v) D) (app (ultEmb M T v) Γ) K' f β w := fun f hf => by
    obtain ⟨g', hg', hfg, h7, h8⟩ := h5 f hf
    refine ⟨g', hg', hfg, h7.1.trans, (Hgt.low_iff hOM hNM hG'.1 hGi (hO.hgt' hgc) h7 ?_ hK'G hwG hK'.1.mem hK'i).1 ⟨c, hO.mem', hTy⟩⟩
    refine Tp_eq_of_subset (hC.1.trans _ hGC) ?_
    rw [← hE', ← Tp_inter (hE.sub_app hN), ← h8, hE.app_inter hN htP]
  -- the new function
  have hZi := hi.mem hZM
  have hcMM := hcM.mem
  have hYi : app (ultEmb M T v) Y ⊆ app (ultEmb M T v) Z := (hi.subset_iff hYM hZM).2 hYZ
  have h7 : ∀ g', g' ∈ app (ultEmb M T v) X → app (app (ultEmb M T v) F) g' ⊆ app (ultEmb M T v) cM := by
    obtain ⟨L, hL, hL', h1⟩ := hi.exists_lvl (c := ![X, F, cM]) (forall_vecCons hX (forall_vecCons hFM (forall_vecCons hcMM forall_vecEmpty)))
    have h2 := (hi.d0 (p := fun _ c => ∀ g, g ∈ c 0 → ∀ y, y ∈ c 1 → y ∈ app (c 2) g → y ∈ c 3) (.ball ⟨_, fun _ _ => rfl⟩ (.ball ⟨_, fun _ _ => rfl⟩ (.imp
      (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))) (c := ![X, L, F, cM])
        (forall_vecCons hX (forall_vecCons hL (forall_vecCons hFM (forall_vecCons hcMM forall_vecEmpty))))).2 fun g hg y _ hy => hF g hg y hy
    have hiL := hi.lvl L hL hL'
    exact fun g' hg' y hy => h2 g' hg' y (hiL.trans _ (hiL.app_mem (hi.map_mem hL hM.trans (h1 1)) (hiL.trans _ (hi.map_mem hL hM.trans (h1 0)) _ hg')) _ hy) hy
  have hK'N := hNM.trans _ hiD.1.mem _ hK'i
  have hwN := hNM.trans _ (hNM.trans _ hiD.1.mem _ hGi) _ hwG
  obtain ⟨L, hL, hYL, h8⟩ := hNM.exists_lvl ![app (ultEmb M T v) D, app (ultEmb M T v) Γ, app (ultEmb M T v) X, app (ultEmb M T v) s, app (ultEmb M T v) F] (forall_vecCons (hi.mem hDM)
    (forall_vecCons (hi.mem hΓM) (forall_vecCons (hi.mem hX) (forall_vecCons (hi.mem hsM) (forall_vecCons (hi.mem hFM) forall_vecEmpty))))) _ (hi.mem hYM)
  obtain ⟨F', hF', hF1, hF2⟩ := hNM.exists_fun (R := fun _ c => c 11 ∈ c 10 → TyW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 11) (c 12) (c 6) ∧
      ∃ g, g ∈ c 7 ∧ GmW (c 4) (c 8) (c 11) g ∧ ∃ α, α ∈ c 2 ∧ α = app (c 9) g ∧ c 12 ∈ α) (by prove_dl)
    (c := ![omega, Vs omega, L, app (ultEmb M T v) D, app (ultEmb M T v) Γ, K', w, app (ultEmb M T v) X, app (ultEmb M T v) s, app (ultEmb M T v) F, app (ultEmb M T v) Y])
    (forall_vecCons (hNM.trans _ hL.mem _ hL.nat) (forall_vecCons (hNM.trans _ hL.mem _ hL.codes) (forall_vecCons hL.mem (forall_vecCons (hi.mem hDM) (forall_vecCons (hi.mem hΓM)
      (forall_vecCons hK'N (forall_vecCons hwN (forall_vecCons (hi.mem hX) (forall_vecCons (hi.mem hsM) (forall_vecCons (hi.mem hFM) (forall_vecCons (hi.mem hYM)
        forall_vecEmpty)))))))))))
    hZi (hi.mem hcMM) fun f _ => by
      by_cases hf : f ∈ app (ultEmb M T v) Y
      · obtain ⟨g', hg', hfg, hαT, β, hβ, hβT⟩ := h6 f hf
        have hβN := hβT.1.1.mem
        have hαL := hL.app_mem (h8 4) (hL.trans _ (h8 2) _ hg')
        have hβα := hαT _ hβ _ (nx₂_sub_nx₃ hNM hβN _ (nx_sub_nx₂ hNM hβN _ (hNM.mem_nx hβN)))
        refine ⟨β, h7 g' hg' _ hβα, fun _ => ?_⟩
        exact ⟨(tyW_iff hNM hL hK'i).2 ⟨hL.trans _ hαL _ hβ, hβT⟩, g', hg', gmW_iff.2 hfg, _, hαL, rfl, hβα⟩
      · exact ⟨∅, (hi.lvl _ hcMM hcM).empty_mem, fun h => (hf h).elim⟩
  refine ⟨F', hF', hF1, fun f hf => ?_⟩
  have h9 := hF2 f (hYi _ hf) hf
  change TyW omega (Vs omega) L (app (ultEmb M T v) D) (app (ultEmb M T v) Γ) K' f (app F' f) w ∧ ∃ g, g ∈ app (ultEmb M T v) X ∧ GmW (app (ultEmb M T v) Γ) (app (ultEmb M T v) s) f g ∧
    ∃ α, α ∈ L ∧ α = app (app (ultEmb M T v) F) g ∧ app F' f ∈ α at h9
  obtain ⟨h10, g', hg', h11, _, -, rfl, h12⟩ := h9
  exact ⟨((tyW_iff hNM hL hK'i).1 h10).2, g', hg', gmW_iff.1 h11, h12⟩

end ZFC

end SetModel
