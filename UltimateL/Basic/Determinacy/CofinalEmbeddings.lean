module

public import UltimateL.Basic.Determinacy.Rounds

/-!
# Elementary embeddings with cofinal range

* `GE A B j M`: the map `j : A → M` between set models is elementary, its range is cofinal, and it is the identity on `B`.
* `GE.comp`: these maps compose with elementary maps with cofinal range.
* `PEmb.map_ty`, `PEmb.map_low`: the statements about almost all `f` in the construction of Martin and Steel are preserved.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

theorem app_cmp_of_isFunc {i j A M x : V} (hj : IsFunc j A M) (hx : x ∈ A) : app (cmp i j) x = app i (app j x) := by
  rw [cmp, hj.dom_eq, app_lam hx]

theorem isFunc_cmp_of {i j A M N : V} (hj : IsFunc j A M) (hi : IsFunc i M N) : IsFunc (cmp i j) A N := by
  have h1 : IsFn (cmp i j) A := by rw [cmp, hj.dom_eq]; exact isFn_lam _
  exact h1.isFunc fun x hx => by rw [app_cmp_of_isFunc hj hx]; exact hi.app_mem (hj.app_mem hx)

namespace PEmb

/-- Elementary maps between set models compose. -/
theorem comp {i j A M N : V} (hj : PEmb j A A M) (hi : PEmb i M M N) (hA : IsMdl A) : PEmb (cmp i j) A A N := by
  have h := fun {x : V} (hx : x ∈ A) => app_cmp_of_isFunc (i := i) hj.func hx
  refine .of_d0 hj.dom hA.trans (isFunc_cmp_of hj.func hi.func) (fun c hc => ?_) ?_ ?_ (fun Q hQ hQ' => ?_) fun {k p} hp c hc => ?_
  · rw [h (hj.dom.fin _ hc), hj.fix c hc, hi.fix c hc]
  · rw [h hj.dom.nat, hj.nat, hi.nat]
  · rw [h hj.dom.codes, hj.codes, hi.codes]
  · rw [h hQ]; exact hi.lvl _ (hj.func.app_mem hQ) (hj.lvl Q hQ hQ')
  · have h1 := hi.d0 hp (c := fun a => app j (c a)) fun a => hj.func.app_mem (hc a)
    have h2 := hj.d0 hp hc
    rw [← h2, ← h1]
    exact iff_of_eq (congrArg _ (funext fun a => h (hc a)))

/-- The identity. -/
theorem refl {A : V} (hA : IsMdl A) (h0 : ∃ x, x ∈ A) : PEmb (lam A fun x => x) A A A := by
  have h := fun {x : V} (hx : x ∈ A) => app_lam (F := fun x => x) hx
  have hD := hA.isDom h0
  refine .of_d0 hD hA.trans ((isFn_lam _).isFunc fun x hx => by rwa [h hx]) (fun c hc => h (hD.fin _ hc)) (h hD.nat) (h hD.codes) (fun Q hQ hQ' => by rwa [h hQ]) fun {k p} hp c hc => ?_
  exact iff_of_eq (congrArg _ (funext fun a => h (hc a)))

variable {i M N : V} (hi : PEmb i M M N) (hM : IsMdl M) (hN : IsMdl N)

include hi

theorem map_succ {x : V} (hx : x ∈ M) (hx' : succ x ∈ M) : app i (succ x) = succ (app i x) :=
  (hi.d0 (p := fun _ c => c 0 = succ (c 1)) (.isSucc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![succ x, x]) (forall_vecCons hx' (forall_vecCons hx forall_vecEmpty))).2 rfl

theorem map_isFunc {f a b : V} (hf : f ∈ M) (ha : a ∈ M) (hb : b ∈ M) : IsFunc (app i f) (app i a) (app i b) ↔ IsFunc f a b :=
  hi.d0 (p := fun _ c => IsFunc (c 0) (c 1) (c 2)) (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![f, a, b])
    (forall_vecCons hf (forall_vecCons ha (forall_vecCons hb forall_vecEmpty)))

/-- The relation between two functions at almost all `f` is preserved. -/
theorem map_low {Γ s Y F F' : V} (hΓ : Γ ∈ M) (hs : s ∈ M) (hY : Y ∈ M) (hF : F ∈ M) (hF' : F' ∈ M)
    (h : ∀ f, f ∈ Y → ∃ g, opair s (opair f g) ∈ Γ ∧ app F f ∈ app F' g) :
    ∀ f, f ∈ app i Y → ∃ g, opair (app i s) (opair f g) ∈ app i Γ ∧ app (app i F) f ∈ app (app i F') g := by
  obtain ⟨L, hL, hL', h1⟩ := hi.exists_lvl (c := ![Γ, Y, F]) (forall_vecCons hΓ (forall_vecCons hY (forall_vecCons hF forall_vecEmpty)))
  have hYL : Y ⊆ L := hL'.trans _ (h1 1)
  have h2 := (hi.d0 (p := fun _ c => ∀ f, f ∈ c 0 → ∃ g, g ∈ c 1 ∧ GmW (c 2) (c 3) f g ∧ ∃ β, β ∈ c 1 ∧ β = app (c 4) f ∧ β ∈ app (c 5) g)
    (.ball ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.gmW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex ⟨_, fun _ _ => rfl⟩
      (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.memApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))))))
    (c := ![Y, L, Γ, s, F, F']) (forall_vecCons hY (forall_vecCons hL (forall_vecCons hΓ (forall_vecCons hs (forall_vecCons hF (forall_vecCons hF' forall_vecEmpty))))))).2 fun f hf => by
      obtain ⟨g, h3, h4⟩ := h f hf
      exact ⟨g, (mem_of_rel hL'.trans (h1 0) h3).2.2, gmW_iff.2 h3, _, hL'.app_mem (h1 2) (hYL _ hf), rfl, h4⟩
  intro f hf
  obtain ⟨g, -, h3, _, -, h4, h5⟩ := h2 f hf
  exact ⟨g, gmW_iff.1 h3, h4 ▸ h5⟩

include hM hN

/-- The statement that almost all `f` have the type `w` is preserved. -/
theorem map_ty {D Γ K X F w : V} (hD : D ∈ M) (hΓ : Γ ∈ M) (hK : K ∈ D) (hX : X ∈ M) (hF : F ∈ M) (hw : w ∈ M) (h : ∀ f, f ∈ X → Ty M D Γ K f (app F f) w) :
    ∀ f, f ∈ app i X → Ty N (app i D) (app i Γ) (app i K) f (app (app i F) f) (app i w) := by
  obtain ⟨L₀, hL₀, hL₀', h1⟩ := hi.exists_lvl (c := ![X, F]) (forall_vecCons hX (forall_vecCons hF forall_vecEmpty))
  have h3 : ∀ {α}, α ∈ L₀ → nx₃ M α ∈ nx₃ M L₀ := fun hα => nx_mem_nx hM (isLvl_nx₂ hM hL₀) (nx_mem_nx hM (hM.isLvl_nx hL₀) (nx_mem_nx hM hL₀' hα))
  have hL' := isLvl_nx₃ hM hL₀
  have hL := hL'.mem
  have hs : L₀ ⊆ nx₃ M L₀ := fun x hx => nx₂_sub_nx₃ hM hL₀ _ (nx_sub_nx₂ hM hL₀ _ (nx_sub hM hL₀' _ hx))
  have h2 := (hi.d0 (p := fun _ c => ∀ f, f ∈ c 6 → ∃ α, α ∈ c 2 ∧ α = app (c 7) f ∧ TyW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) f α (c 8)) (by prove_dl)
    (c := ![omega, Vs omega, nx₃ M L₀, D, Γ, K, X, F, w]) (forall_vecCons hi.dom.nat (forall_vecCons hi.dom.codes (forall_vecCons hL (forall_vecCons hD (forall_vecCons hΓ
      (forall_vecCons (hM.trans _ hD _ hK) (forall_vecCons hX (forall_vecCons hF (forall_vecCons hw forall_vecEmpty)))))))))).2 fun f hf => by
        have h4 := hL₀'.app_mem (h1 1) (hL₀'.trans _ (h1 0) _ hf)
        exact ⟨_, hs _ h4, rfl, (tyW_iff hM hL' hK).2 ⟨h3 h4, h f hf⟩⟩
  intro f hf
  obtain ⟨_, -, rfl, h4⟩ := h2 f hf
  change TyW (app i omega) (app i (Vs omega)) (app i (nx₃ M L₀)) (app i D) (app i Γ) (app i K) f (app (app i F) f) (app i w) at h4
  rw [hi.nat, hi.codes] at h4
  exact ((tyW_iff hN (hi.lvl _ hL hL') (hi.map_mem hD hM.trans hK)).1 h4).2

end PEmb

/-! ### Embeddings of a fixed model -/

/-- The map `j : A → M` between set models is elementary, its range is cofinal, and it is the identity on `B`. -/
structure GE (A B j M : V) : Prop where
  mdl : IsMdl M
  emb : PEmb j A A M
  cof : Cofin j A M
  fix : ∀ x, x ∈ B → app j x = x

theorem gE_iff {A B j M : V} : GE A B j M ↔ IsMdl M ∧ PEmb j A A M ∧ Cofin j A M ∧ ∀ x, x ∈ B → app j x = x :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, h3, h4⟩⟩

@[defn] protected theorem DP.gE {f₀ f₁ f₂ f₃ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) : DP fun c => GE (f₀ c) (f₁ c) (f₂ c) (f₃ c) :=
  (by prove_def : DP fun c => _).congr fun _ => gE_iff

namespace GE

theorem refl {A B : V} (hA : IsMdl A) (hB : B ∈ A) : GE A B (lam A fun x => x) A := by
  have h := fun {x : V} (hx : x ∈ A) => app_lam (F := fun x => x) hx
  exact ⟨hA, .refl hA ⟨B, hB⟩, fun y hy => let ⟨Q, hQ, h1⟩ := hA.lvl y hy; ⟨Q, hQ, by rwa [h hQ.mem]⟩, fun x hx => h (hA.trans _ hB _ hx)⟩

variable {A B j M : V} (h : GE A B j M) (hA : IsMdl A)

include h hA

theorem comp {i N : V} (hi : PEmb i M M N) (hc : Cofin i M N) (hN : IsMdl N) (hB : B ⊆ A) (hf : ∀ x, x ∈ B → app i x = x) : GE A B (cmp i j) N := by
  refine ⟨hN, h.emb.comp hi hA, fun y hy => ?_, fun x hx => by rw [app_cmp_of_isFunc h.emb.func (hB _ hx), h.fix x hx, hf x hx]⟩
  obtain ⟨Q, hQ, h1⟩ := hc y hy
  obtain ⟨Q', hQ', h2⟩ := h.cof Q hQ.mem
  refine ⟨Q', hQ', ?_⟩
  rw [app_cmp_of_isFunc h.emb.func hQ'.mem]
  exact (hi.lvl _ (h.emb.mem hQ'.mem) (h.emb.lvl _ hQ'.mem hQ')).trans _ (hi.map_mem (h.emb.mem hQ'.mem) h.mdl.trans h2) _ h1

omit hA in
/-- The constants are mapped to constants. -/
theorem mc {D Γ Z R c c' : V} (h1 : MC A D Γ Z R c c') : MC M (app j D) (app j Γ) (app j Z) (app j R) (app j c) (app j c') := h1.map h.emb h.cof h.mdl

end GE

end SetModel
