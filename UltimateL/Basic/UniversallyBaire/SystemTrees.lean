module

public import UltimateL.Basic.UniversallyBaire.InitialTrees
public import UltimateL.Basic.UniversallyBaire.SmallExtensionMeasures

/-!
# The two trees of a countable system of measures

Let `σ` be a sequence of ultrafilters and `E` a set of pairs of a natural number and a finite sequence of natural numbers. They define the set of
the reals `x` for which there is `e : ω → ω` such that `(e(n), x ↾ n) ∈ E` for all `n` and `⟨σ(e(n))⟩` is countably complete, that is, every sequence of sets
of these ultrafilters has a thread (`CC`).

* The tree with the condition `Cond₁` searches for `x`, `e` and an eventual thread `t` through uniform sets `B(e ↾ (n + 1))`. The real `x` is in the
  set (`exists_of_mem_proj₁`), and conversely a thread gives a branch, also in an outer model (`mem_proj₁`).
* The tree with the condition `Cond₂` is a form of the Martin–Solovay tree, with functions of `V` in place of the ordinals that they represent in the ultrapowers. It searches for `x` and functions `φ_s`, for the finite sequences `s`, that decrease
  along the ultrafilters `σ(e(n))` for the sequences `e` admitted by `E` and `x`. No such `e` gives a countably complete sequence (`not_cc_of_mem_proj₂`).

The trees are on an ordinal `α`, and `π` is a function on `α` that enumerates the values of the sequences.

## References

* D. A. Martin and R. M. Solovay, *A basis theorem for Σ¹₃ sets of reals*, Ann. of Math. 89 (1969).
-/

@[expose] public section

namespace SetModel

universe u v

section Basic

variable {V : Type u} [L.Structure V] [IsZFC V] {U : Type v} [L.Structure U] [IsZFC U]

theorem pfst_of_ne {x : V} (h : ¬ ∃ a b, x = opair a b) : pfst x = ∅ := by
  refine eq_empty_iff.2 fun z hz => ?_
  rw [pfst, mem_sUnion] at hz
  obtain ⟨y, hy, -⟩ := hz
  obtain ⟨-, a, ha⟩ := (mem_sep).1 hy
  exact h ⟨y, a, ha⟩

@[simp] theorem EndEmb.map_pfst (e : EndEmb V U) (x : V) : e (pfst x) = pfst (e x) := by
  by_cases h : ∃ a b, x = opair a b
  · obtain ⟨a, b, rfl⟩ := h; simp
  · rw [pfst_of_ne h, pfst_of_ne fun ⟨a, b, h'⟩ => let ⟨y, z, h2, _⟩ := e.opair_eq h'; h ⟨y, z, h2⟩, e.map_empty]

theorem rst_lam {a b : V} {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) (h : b ⊆ a) : rst (lam a F) b = lam b F :=
  ((isFn_lam a hF).rst h).ext (isFn_lam b hF) fun u hu => by rw [(isFn_lam a hF).app_rst h hu, app_lam (h u hu) hF, app_lam hu hF]

theorem IsTrans.snd_mem {T a b : V} (hT : IsTrans T) (h : opair a b ∈ T) : b ∈ T := by
  have h1 : upair a b ∈ opair a b := by unfold opair; exact mem_upair.2 (.inr rfl)
  exact hT _ (hT _ h _ h1) _ (mem_upair.2 (.inr rfl))

end Basic

section Trees

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The condition of the tree that searches for a thread. The value `app π (t j)` is `((m, e(j)), t(j))`. -/
def Cond₁ (π E B k s t : V) : Prop := pfst (pfst (app π (app t ∅))) ∈ (omega : V) ∧ opair (psnd (pfst (app π (app t k)))) (rst s k) ∈ E ∧
  (pfst (pfst (app π (app t ∅))) ⊆ k → lam k (fun j => psnd (app π (app t j))) ∈ app B (lam (succ k) fun j => psnd (pfst (app π (app t j)))))

@[defn] protected theorem DP.cond₁ {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆) :
    DP fun c => Cond₁ (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) := by unfold Cond₁; prove_def

/-- The condition of the second tree, a form of the Martin–Solovay tree. The value `app π (t j)` is the function `φ_s` for `s = ν(j)`. -/
def Cond₂ (π E ν R σ k s t : V) : Prop := ∀ j j' n, j ∈ succ k → j' ∈ succ k → n ∈ k → IsFunc (app ν j') (succ (succ n)) omega →
  app ν j = rst (app ν j') (succ n) → (∀ l, l ∈ succ (succ n) → opair (app (app ν j') l) (rst s l) ∈ E) →
    opair (opair (app π (app t j)) (app π (app t j'))) (opair n (app σ (app (app ν j') (succ n)))) ∈ R

@[defn] protected theorem DP.cond₂ {n : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ : (Fin n → V) → V} (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) (h₆ : DT f₆)
    (h₇ : DT f₇) (h₈ : DT f₈) : DP fun c => Cond₂ (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) := by unfold Cond₂; prove_def

/-- The quadruples `((f, f'), (n, U))` for which `f'(u) ∈ f(u ↾ n)` for `U`-almost all sequences `u` of length `n + 1`. -/
noncomputable def decR (κ F : V) : V := sep (prod (prod F F) (prod omega (cms κ (Vs κ)))) fun z =>
  sep (Vs κ) (fun u => IsFn u (succ (pfst (psnd z))) → app (psnd (pfst z)) u ∈ app (pfst (pfst z)) (rst u (pfst (psnd z)))) ∈ psnd (psnd z)

theorem mem_decR {κ F f f' n U : V} : opair (opair f f') (opair n U) ∈ decR κ F ↔ ((f ∈ F ∧ f' ∈ F) ∧ n ∈ (omega : V) ∧ U ∈ cms κ (Vs κ)) ∧
    sep (Vs κ) (fun u => IsFn u (succ n) → app f' u ∈ app f (rst u n)) ∈ U := by
  rw [show opair (opair f f') (opair n U) ∈ decR κ F ↔ _ from mem_sep, opair_mem_prod, opair_mem_prod, opair_mem_prod]
  simp only [pfst_opair, psnd_opair]

/-- A real in the projection of the first tree is in the set given by the system. -/
theorem exists_of_mem_proj₁ {π E B σ x α : V} (hE : E ⊆ prod omega (fins (prod omega omega)))
    (hB : ∀ e, IsFunc e omega omega → ¬ CC (lam omega fun n => app σ (app e n)) → ¬ Thr (lam omega fun n => app B (rst e (succ n))))
    (hx : x ∈ proj (iniTree α (Cond₁ π E B)) α) : ∃ e, IsFunc e omega omega ∧ CC (lam omega fun n => app σ (app e n)) ∧
      ∀ n, n ∈ (omega : V) → opair (app e n) (rst x n) ∈ E := by
  obtain ⟨y, hy, h⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  let m : V := pfst (pfst (app π (app y ∅)))
  let e : V := lam omega fun n => psnd (pfst (app π (app y n)))
  let t : V := lam omega fun n => psnd (app π (app y n))
  have hya : ∀ k, k ∈ (omega : V) → ∀ j, j ∈ succ k → app (rst y (succ k)) j = app y j := fun k hk j hj =>
    hy.app_rst (mem_omega_subset (succ_mem_omega hk)) hj
  have h0 : ∀ k, k ∈ (omega : V) → ∅ ∈ succ k := fun k hk => (isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hk)).2 fun z hz => (notMem_empty z hz).elim
  have h1 : ∀ k, k ∈ (omega : V) → m ∈ (omega : V) ∧ opair (app e k) (rst x k) ∈ E ∧ (m ⊆ k → rst t k ∈ app B (rst e (succ k))) := fun k hk => by
    obtain ⟨h2, h3, h4⟩ := h k hk
    rw [hya k hk ∅ (h0 k hk)] at h2 h4
    rw [hya k hk k (mem_succ.2 (.inr rfl)), rst_rst fun z hz => mem_succ.2 (.inl hz)] at h3
    refine ⟨h2, by rw [show app e k = _ from app_lam hk]; exact h3, fun hm => ?_⟩
    have h5 := h4 hm
    rw [show rst t k = _ from rst_lam (by prove_def) (mem_omega_subset hk), show rst e (succ k) = _ from rst_lam (by prove_def) (mem_omega_subset (succ_mem_omega hk))]
    have h6 : lam k (fun j => psnd (app π (app (rst y (succ k)) j))) = lam k fun j => psnd (app π (app y j)) :=
      lam_congr fun j hj => by rw [hya k hk j (mem_succ.2 (.inl hj))]
    have h7 : lam (succ k) (fun j => psnd (pfst (app π (app (rst y (succ k)) j)))) = lam (succ k) fun j => psnd (pfst (app π (app y j))) :=
      lam_congr fun j hj => by rw [hya k hk j hj]
    rwa [h6, h7] at h5
  have he : IsFunc e omega omega := (isFn_lam _).isFunc fun n hn => (opair_mem_prod.1 (hE _ (h1 n hn).2.1)).1
  refine ⟨e, he, ?_, fun n hn => (h1 n hn).2.1⟩
  by_contra hcc
  exact hB e he hcc ⟨t, isFn_lam _, m, (h1 _ empty_mem_omega).1, fun n hn hmn => by rw [app_lam hn]; exact (h1 n hn).2.2 hmn⟩

/-- An eventual thread gives a branch of the first tree, also in an outer model. -/
theorem EndEmb.mem_proj₁ {U : Type v} [L.Structure U] [IsZFC U] (j : EndEmb V U) {π ρ E B Y S α : V} (hY : IsTrans Y) (hS : prod (prod omega omega) Y ⊆ S)
    (hρ : ∀ z, z ∈ S → app ρ z ∈ α ∧ app π (app ρ z) = z) {x e : U} (hx : IsFunc x omega omega) (he : IsFunc e omega omega)
    (heE : ∀ n, n ∈ (omega : U) → opair (app e n) (rst x n) ∈ j E) (hBY : ∀ n, n ∈ (omega : U) → app (j B) (rst e (succ n)) ⊆ j Y)
    (ht : Thr (lam omega fun n => app (j B) (rst e (succ n)))) : x ∈ proj (j (iniTree α (Cond₁ π E B))) (j α) := by
  obtain ⟨t, ht, m, hm, h1⟩ := ht
  have h2 : ∀ n, n ∈ (omega : U) → m ⊆ n → rst t n ∈ app (j B) (rst e (succ n)) := fun n hn hmn => by have := h1 n hn hmn; rwa [app_lam hn] at this
  have hY' : IsTrans (j Y) := j.isTrans_iff.2 hY
  have htY : ∀ n, n ∈ (omega : U) → app t n ∈ j Y := fun n hn => by
    have hl := isOrd_omega.union_mem (succ_mem_omega hn) hm
    have h3 := hBY _ hl _ (h2 _ hl fun z hz => mem_union.2 (.inr hz))
    exact hY'.snd_mem (hY' _ h3 _ (opair_mem_rst.2 ⟨ht.mem_iff.2 ⟨n, hn, rfl⟩, mem_union.2 (.inl (mem_succ.2 (.inr rfl)))⟩))
  let g : U := lam omega fun n => opair (opair m (app e n)) (app t n)
  have hg : ∀ n, n ∈ (omega : U) → app g n = opair (opair m (app e n)) (app t n) := fun n hn => app_lam hn
  have hgS : ∀ n, n ∈ (omega : U) → app g n ∈ j S := fun n hn => j.subset_iff.2 hS _ (by
    rw [hg n hn, j.map_prod, j.map_prod, j.map_omega]; exact opair_mem_prod.2 ⟨opair_mem_prod.2 ⟨hm, he.app_mem hn⟩, htY n hn⟩)
  have hρ' : ∀ z, z ∈ j S → app (j ρ) z ∈ j α ∧ app (j π) (app (j ρ) z) = z := fun z hz => by
    obtain ⟨w, hw, rfl⟩ := j.mem_map.1 hz
    rw [← j.map_app, ← j.map_app, j.mem_iff, j.eq_iff]; exact hρ w hw
  let y : U := lam omega fun n => app (j ρ) (app g n)
  have hy : IsFunc y omega (j α) := (isFn_lam _).isFunc fun n hn => by rw [show app y n = _ from app_lam hn]; exact (hρ' _ (hgS n hn)).1
  refine j.mem_proj_iniTree (by prove_def) hx hy fun k s t₀ hk hs ht₀ hsx hty => ?_
  have hk' := j.mem_omega_iff.2 hk
  have hsk := mem_omega_subset (succ_mem_omega hk')
  rw [j.map_succ] at hsx hty
  have hv : ∀ l, l ∈ succ k → j (app π (app t₀ l)) = opair (opair m (app e (j l))) (app t (j l)) := fun l hl => by
    have hl' : j l ∈ succ (j k) := by rw [← j.map_succ]; exact j.mem_iff.2 hl
    rw [j.map_app, j.map_app, hty, hy.app_rst hsk hl', show app y (j l) = _ from app_lam (hsk _ hl'), (hρ' _ (hgS _ (hsk _ hl'))).2, hg _ (hsk _ hl')]
  have hkk : k ∈ succ k := mem_succ.2 (.inr rfl)
  have h0 : ∅ ∈ succ k := (isOrd_empty.mem_succ_iff (isOrd_of_mem_omega hk)).2 fun z hz => (notMem_empty z hz).elim
  have hm0 : j (pfst (pfst (app π (app t₀ ∅)))) = m := by rw [j.map_pfst, j.map_pfst, hv _ h0, pfst_opair, pfst_opair]
  refine ⟨j.mem_omega_iff.1 (by rw [hm0]; exact hm), ?_, fun hmk => ?_⟩
  · rw [← j.mem_iff, j.map_opair, j.map_psnd, j.map_pfst, hv k hkk, pfst_opair, psnd_opair, j.map_rst, hsx, rst_rst fun z hz => mem_succ.2 (.inl hz)]
    exact heE _ hk'
  · have h3 := h2 (j k) hk' (by rw [← hm0]; exact j.subset_iff.2 hmk)
    have h6 : j (lam k fun l => psnd (app π (app t₀ l))) = lam (j k) (app t) := j.map_lam fun l hl => by rw [j.map_psnd, hv l (mem_succ.2 (.inl hl)), psnd_opair]
    have h7 : j (lam (succ k) fun l => psnd (pfst (app π (app t₀ l)))) = lam (j (succ k)) (app e) := j.map_lam fun l hl => by
      rw [j.map_psnd, j.map_pfst, hv l hl, pfst_opair, psnd_opair]
    rw [← j.mem_iff, j.map_app, h6, h7, j.map_succ]
    rwa [show lam (j k) (app t) = rst t (j k) from (isFn_lam _).ext (ht.rst (mem_omega_subset hk')) fun l hl => by rw [app_lam hl, ht.app_rst (mem_omega_subset hk') hl],
      show lam (succ (j k)) (app e) = rst e (succ (j k)) from (isFn_lam _).ext (he.isFn.rst hsk) fun l hl => by rw [app_lam hl, he.app_rst hsk hl]]

/-- A real in the projection of the second tree is not in the set given by the system. -/
theorem EndEmb.not_cc_of_mem_proj₂ {W : Type u} [L.Structure W] [IsZFC W] (i : EndEmb V W) {κ F : V} {π E ν σ x α e : W}
    (hν : ∀ s, s ∈ fins (prod (omega : W) omega) → ∃ j, j ∈ (omega : W) ∧ app ν j = s) (hσ : ∀ a, a ∈ (omega : W) → ∃ Z, Z ∈ app σ a)
    (hx : x ∈ proj (iniTree α (Cond₂ π E ν (i (decR κ F)) σ)) α) (he : IsFunc e omega omega) (heE : ∀ n, n ∈ (omega : W) → opair (app e n) (rst x n) ∈ E) :
    ¬ CC (lam omega fun n => app σ (app e n)) := by
  intro hcc
  obtain ⟨y, hy, h⟩ := exists_of_mem_proj_iniTree (by prove_def) hx
  have hxf := (mem_proj.1 hx).1
  obtain ⟨J, -, hJ⟩ := exists_fn (R := fun n j => j ∈ (omega : W) ∧ app ν j = rst e (succ n)) (omega : W) fun n hn =>
    hν _ (IsFunc.mem_fins_omega (he.rst (mem_omega_subset (succ_mem_omega hn))) hn)
  let φ : W → W := fun n => app π (app y (app J n))
  -- the functions decrease on a large set
  have key : ∀ n, n ∈ (omega : W) → ∃ Z, Z ∈ app σ (app e (succ n)) ∧ ∀ z, z ∈ Z → IsFn z (succ n) → app (φ (succ n)) z ∈ app (φ n) (rst z n) := fun n hn => by
    have hn' := succ_mem_omega hn
    obtain ⟨h1, h2⟩ := hJ n hn
    obtain ⟨h3, h4⟩ := hJ _ hn'
    have hk1 := isOrd_omega.union_mem h1 h3
    have hk := isOrd_omega.union_mem hk1 hn'
    have hkO := isOrd_of_mem_omega hk
    have hsk := mem_omega_subset (succ_mem_omega hk)
    have hs2 := mem_omega_subset (succ_mem_omega hn')
    have hj1 : app J n ∈ succ ((app J n ∪ app J (succ n)) ∪ succ n) := ((isOrd_of_mem_omega h1).mem_succ_iff hkO).2 fun z hz => mem_union.2 (.inl (mem_union.2 (.inl hz)))
    have hj2 : app J (succ n) ∈ succ ((app J n ∪ app J (succ n)) ∪ succ n) := ((isOrd_of_mem_omega h3).mem_succ_iff hkO).2 fun z hz => mem_union.2 (.inl (mem_union.2 (.inr hz)))
    have hns : succ n ∈ succ (succ n) := mem_succ.2 (.inr rfl)
    have h5 := h _ hk (app J n) (app J (succ n)) n hj1 hj2 (mem_union.2 (.inr (mem_succ.2 (.inr rfl)))) (by rw [h4]; exact he.rst hs2)
      (by rw [h2, h4, rst_rst fun z hz => mem_succ.2 (.inl hz)]) fun l hl => by
        have hl' := hs2 _ hl
        rw [h4, he.app_rst hs2 hl, rst_rst fun z hz => ?_]
        · exact heE l hl'
        · have h6 : l ∈ succ ((app J n ∪ app J (succ n)) ∪ succ n) := ((isOrd_of_mem_omega hl').mem_succ_iff hkO).2 fun z hz =>
            mem_union.2 (.inr (((isOrd_of_mem_omega hl').mem_succ_iff (isOrd_of_mem_omega hn')).1 hl z hz))
          exact hkO.succ.trans hz h6
    rw [hy.app_rst hsk hj1, hy.app_rst hsk hj2, h4, he.app_rst hs2 hns] at h5
    obtain ⟨a, b, h6, h7, h8⟩ := i.opair_mem.1 h5
    obtain ⟨f, f', rfl, h9, h10⟩ := i.opair_eq h7.symm
    obtain ⟨n₀, U, rfl, rfl, h11⟩ := i.opair_eq h8.symm
    obtain ⟨-, h12⟩ := mem_decR.1 h6
    refine ⟨i _, by rw [h11]; exact i.mem_iff.2 h12, fun z hz hzf => ?_⟩
    obtain ⟨u, hu, rfl⟩ := i.mem_map.1 hz
    rw [show φ (succ (i n₀)) = i f' from h10, show φ (i n₀) = i f from h9, ← i.map_rst, ← i.map_app, ← i.map_app, i.mem_iff]
    exact ((mem_sep).1 hu).2 (i.isFn_iff.1 (by rw [i.map_succ]; exact hzf))
  obtain ⟨B, -, hB⟩ := exists_fn (R := fun m Z => Z ∈ app σ (app e m) ∧ ∀ n, n ∈ (omega : W) → m = succ n → ∀ z, z ∈ Z → IsFn z (succ n) →
      app (app π (app y (app J (succ n)))) z ∈ app (app π (app y (app J n))) (rst z n)) (omega : W) fun m hm => by
    rcases omega_cases hm with rfl | ⟨n, hn, rfl⟩
    · obtain ⟨Z, hZ⟩ := hσ _ (he.app_mem hm)
      exact ⟨Z, hZ, fun n _ h => (succ_ne_empty n h.symm).elim⟩
    · obtain ⟨Z, hZ, h1⟩ := key n hn
      exact ⟨Z, hZ, fun n' _ h => by obtain rfl := succ_inj h; exact h1⟩
  obtain ⟨t, ht, m, hm, h1⟩ := hcc B fun n hn => by rw [app_lam hn]; exact (hB n hn).1
  refine not_descending_from (F := fun n => app (app π (app y (app J n))) (rst t n)) (by prove_def) hm fun n hn hmn => ?_
  have hn' := succ_mem_omega hn
  have h2 := (hB _ hn').2 n hn rfl _ (h1 _ hn' fun z hz => mem_succ.2 (.inl (hmn z hz))) (ht.rst (mem_omega_subset hn'))
  rwa [rst_rst fun z hz => mem_succ.2 (.inl hz)] at h2

end Trees

end SetModel
