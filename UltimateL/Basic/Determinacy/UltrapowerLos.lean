module

public import UltimateL.Basic.Determinacy.ExtenderUltrapower

/-!
# Łoś's theorem for ultrapowers by extenders

Let `N` be the ultrapower of the model `M` by the extender `E`.

* `UltCtx.los`: a bounded formula holds in `N` for the elements that the functions `f₁, …, f_k` and `e` represent if and only if it holds for
  `f₁(u), …, f_k(u)` for almost all `u`.
* `UltCtx.exists_common`: finitely many elements of `N` are represented with the same `e`.

## References

* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 1.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ}

theorem exists_eq_var {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) : ∃ i : Fin n, t = Term.var (Sum.inr i) := by
  rcases t with ⟨a | i⟩ | ⟨f, _⟩
  · exact a.elim
  · exact ⟨i, rfl⟩
  · exact f.elim

/-- Bounded formulas about finitely many values of functions at `x`, when these values belong to `Q`. -/
theorem D0.values : ∀ {m n : ℕ} {P : ∀ A : ZModel.{u}, (Fin n → A) → (Fin m → A) → Prop} {f : Fin m → ∀ A : ZModel.{u}, (Fin n → A) → A}
    {Q x : ∀ A : ZModel.{u}, (Fin n → A) → A},
    D0 (fun A (c : Fin (n + m) → A) => P A (fun i => c (Fin.castAdd m i)) fun i => c (Fin.natAdd n i)) → (∀ i, Vr (f i)) → Vr Q → Vr x →
    D0 fun A c => ∃ w : Fin m → A, (∀ i, w i ∈ Q A c ∧ w i = app (f i A c) (x A c)) ∧ P A c w
  | 0, n, P, f, Q, x, hP, _, _, _ => by
    refine (hP.subst (t := fun i A c => c i) fun i => ⟨i, fun _ _ => rfl⟩).congr fun A c => ?_
    constructor
    · rintro ⟨w, -, h⟩
      obtain rfl : w = fun i => c (Fin.natAdd n i) := funext fun i => i.elim0
      exact h
    · exact fun h => ⟨_, fun i => i.elim0, h⟩
  | m + 1, n, P, f, Q, x, hP, hf, hQ, hx => by
    have h1 : D0 (fun A (c : Fin (n + 1 + m) → A) => P A (Fin.init fun i => c (Fin.castAdd m i))
        (Fin.cons (c (Fin.castAdd m (Fin.last n))) fun i => c (Fin.natAdd (n + 1) i) : Fin (m + 1) → A)) := by
      refine (hP.subst (t := Fin.addCases (fun i A c => c (Fin.castAdd m i.castSucc))
        (Fin.cases (fun A c => c (Fin.castAdd m (Fin.last n))) fun i A c => c (Fin.natAdd (n + 1) i))) fun i => ?_).congr fun A c => ?_
      · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · simp only [Fin.addCases_left]; exact ⟨_, fun _ _ => rfl⟩
        · simp only [Fin.addCases_right]
          refine Fin.cases ?_ (fun i => ?_) i
          · exact ⟨_, fun _ _ => rfl⟩
          · exact ⟨_, fun _ _ => rfl⟩
      · refine iff_of_eq (congrArg₂ (P A) (funext fun i => ?_) (funext fun i => ?_))
        · simp [Fin.init]
        · simp only [Fin.addCases_right]
          refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have h2 := D0.values (P := fun A c w => P A (Fin.init c) (Fin.cons (c (Fin.last n)) w : Fin (m + 1) → A)) (f := fun i A c => f i.succ A (Fin.init c))
      (Q := fun A c => Q A (Fin.init c)) (x := fun A c => x A (Fin.init c)) h1 (fun i => (hf _).init) hQ.init hx.init
    refine (D0.bex (P := fun A c y => y = app (f 0 A c) (x A c) ∧ ∃ w : Fin m → A, (∀ i, w i ∈ Q A c ∧ w i = app (f i.succ A c) (x A c)) ∧
      P A c (Fin.cons y w : Fin (m + 1) → A)) hQ (.and (.eqApp (hf 0).init hx.init ⟨_, fun _ _ => rfl⟩) (h2.congr fun A c => by simp))).congr fun A c => ?_
    constructor
    · rintro ⟨w, h3, h4⟩
      exact ⟨w 0, (h3 0).1, (h3 0).2, Fin.tail w, fun i => h3 i.succ, by rwa [Fin.cons_self_tail]⟩
    · rintro ⟨y, hy, hy', w, h3, h4⟩
      exact ⟨Fin.cons y w, Fin.cases ⟨hy, hy'⟩ h3, h4⟩

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

namespace UltCtx

variable {M W E P B C N v : V} (h : UltCtx M W E P B C)

include h

/-- A function that is defined by a bounded formula belongs to the model. -/
theorem lam_mem {k : ℕ} {R : ∀ A : ZModel.{u}, (Fin (k + 2) → A) → Prop} (hR : D0 R) {c : Fin k → V} (hc : ∀ i, c i ∈ M) {b : V} (hb : b ∈ M)
    {F : V → V} (hF : DT fun d : Fin 1 → V => F (d 0)) (hFb : ∀ u, u ∈ B → F u ∈ b)
    (h1 : ∀ u, u ∈ B → ∀ y, y ∈ b → (R ⟨V⟩ (Fin.snoc (Fin.snoc c u : Fin (k + 1) → V) y) ↔ y = F u)) : lam B F ∈ Fun M B := by
  obtain ⟨f, hf, hf1, hf2⟩ := h.mdl.exists_fun hR hc h.B_mem hb fun u hu => ⟨F u, hFb u hu, (h1 u hu _ (hFb u hu)).2 rfl⟩
  rw [show lam B F = f from (isFn_lam B hF).ext hf1.isFn fun u hu => by rw [app_lam hu hF, (h1 u hu _ (hf1.app_mem hu)).1 (hf2 u hu)] ]
  exact mem_Fun.2 ⟨hf, hf1.isFn⟩

/-- The values of a function in the model belong to one level. -/
theorem exists_lvl_values {k : ℕ} {c : Fin k → V} (hc : ∀ i, c i ∈ Fun M B) : ∃ Q, IsLvl M Q ∧ B ∈ Q ∧ (∀ i, c i ∈ Q) ∧ ∀ i u, u ∈ B → app (c i) u ∈ Q := by
  obtain ⟨Q, hQ, hBQ, hcQ⟩ := h.mdl.exists_lvl c (fun i => (mem_Fun.1 (hc i)).1) B h.B_mem
  exact ⟨Q, hQ, hBQ, hcQ, fun i u hu => hQ.app_mem (hcQ i) (hQ.trans _ hBQ u hu)⟩

end UltCtx

/-- The function `u ↦ f(u(i))`. -/
noncomputable def cmpA (B f i : V) : V := lam B fun u => app f (app u i)

@[defn] protected theorem DT.cmpA {f g k : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hk : DT k) : DT fun c => cmpA (f c) (g c) (k c) := by
  unfold SetModel.cmpA; prove_def

theorem app_cmpA {B f i u : V} (hu : u ∈ B) : app (cmpA B f i) u = app f (app u i) := by rw [cmpA, app_lam hu]

namespace UltCtx

variable {M W E P B C N v : V} (h : UltCtx M W E P B C)

include h

theorem cmpA_mem {f i : V} (hf : f ∈ Fun M B) (hi : i ∈ (omega : V)) : cmpA B f i ∈ Fun M B := by
  obtain ⟨Q, hQ, hBQ, hfQ, hv⟩ := h.exists_lvl_values (c := ![f]) (forall_vecCons hf forall_vecEmpty)
  refine h.lam_mem (R := fun _ c => ∃ w, w ∈ c 0 ∧ w = app (c 3) (c 2) ∧ c 4 = app (c 1) w)
    (.bex ⟨_, fun _ _ => rfl⟩ (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (c := ![B, f, i])
    (forall_vecCons h.B_mem (forall_vecCons (mem_Fun.1 hf).1 (forall_vecCons (h.nat_mem hi) forall_vecEmpty))) hQ.mem (by prove_def)
    (fun u hu => hv 0 _ (h.appB u hu i)) fun u hu y _ => ?_
  exact ⟨fun ⟨w, _, h1, h2⟩ => h1 ▸ h2, fun h1 => ⟨_, h.appB u hu i, rfl, h1⟩⟩

end UltCtx

end ZF

section ZFC

variable [IsZFC V]

namespace UltCtx

variable {M W E P B C N v : V} (h : UltCtx M W E P B C)

include h

/-- A property of the pairs `(u, u)` holds for almost all pairs of the ultrafilter of `(e, e)`. -/
theorem al_diag {e : V} (he : e ∈ C) {q : V → V → Prop} : Al E P (tw e e) (fun u => q (app u ∅) (app u (succ ∅))) ↔ Al E P e fun u => q u u := by
  have h1 := h.twC he he
  have h2 := h.al_app h1 empty_mem_omega (p := fun u => q u u)
  rw [app_tw_zero] at h2
  rw [h2]
  have h3 : app (tw e e) (succ ∅) = app (tw e e) ∅ := by rw [app_tw_zero, app_tw_one]
  exact ⟨h.al_pair h1 h1 empty_mem_omega one_mem_omega empty_mem_omega empty_mem_omega rfl h3 (q := q),
    h.al_pair h1 h1 empty_mem_omega empty_mem_omega empty_mem_omega one_mem_omega rfl h3.symm (q := q)⟩

end UltCtx

namespace UltCtx

variable {M W E P B C N v : V} (h : UltCtx M W E P B C)

include h

section

variable (hU : IsUlt E P B C M N v)

include hU

theorem eq_iff_al {f g e : V} (hf : f ∈ Fun M B) (hg : g ∈ Fun M B) (he : e ∈ C) :
    app v (opair f e) = app v (opair g e) ↔ Al E P e fun u => app f u = app g u :=
  (hU.eq_iff f hf e he g hg e he).trans (h.al_diag he (q := fun u w => app f u = app g w))

theorem mem_iff_al {f g e : V} (hf : f ∈ Fun M B) (hg : g ∈ Fun M B) (he : e ∈ C) :
    app v (opair f e) ∈ app v (opair g e) ↔ Al E P e fun u => app f u ∈ app g u :=
  (hU.mem_iff f hf e he g hg e he).trans (h.al_diag he (q := fun u w => app f u ∈ app g w))

theorem app_cmpA {f e i : V} (hf : f ∈ Fun M B) (he : e ∈ C) (hi : i ∈ (omega : V)) : app v (opair (cmpA B f i) e) = app v (opair f (app e i)) := by
  have hei := h.appC e he i
  rw [hU.eq_iff _ (h.cmpA_mem hf hi) e he f hf _ hei]
  have hz := h.twC he hei
  have h1 := h.al_nest hz empty_mem_omega hi one_mem_omega (by rw [app_tw_zero, app_tw_one])
  refine (h.al_and hz (h.al_mem hz) h1).mono fun u ⟨hu, h2⟩ => ?_
  rw [SetModel.app_cmpA (h.appB u hu ∅), h2]

omit hU in
theorem em_mem_al {f g e : V} (hf : f ∈ Fun M B) (hg : g ∈ Fun M B) (he : e ∈ C) :
    Al E P e (fun u => app f u ∈ app g u) ∨ Al E P e fun u => app f u ∉ app g u :=
  (h.em_mem (mem_Fun.1 hf).1 (mem_Fun.1 hg).1 (h.twC he he) empty_mem_omega one_mem_omega).imp
    (h.al_diag he (q := fun u w => app f u ∈ app g w)).1 (h.al_diag he (q := fun u w => app f u ∉ app g w)).1

omit hU in
theorem em_eq_al {f g e : V} (hf : f ∈ Fun M B) (hg : g ∈ Fun M B) (he : e ∈ C) :
    Al E P e (fun u => app f u = app g u) ∨ Al E P e fun u => app f u ≠ app g u := by
  obtain ⟨Q, hQ, -, -, hv⟩ := h.exists_lvl_values (c := ![f, g]) (forall_vecCons hf (forall_vecCons hg forall_vecEmpty))
  have h1 := h.al_em he (p := fun _ c => ∃ w, w ∈ c 2 ∧ w = app (c 0) (c 3) ∧ w = app (c 1) (c 3))
    (.bex ⟨_, fun _ _ => rfl⟩ (.and (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
      (.eqApp ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (c := ![f, g, Q])
    (forall_vecCons (mem_Fun.1 hf).1 (forall_vecCons (mem_Fun.1 hg).1 (forall_vecCons hQ.mem forall_vecEmpty)))
  have key : ∀ u, u ∈ B → ((∃ w, w ∈ Q ∧ w = app f u ∧ w = app g u) ↔ app f u = app g u) :=
    fun u hu => ⟨fun ⟨_, _, h1, h2⟩ => h1.symm.trans h2, fun h1 => ⟨_, hv 0 u hu, rfl, h1⟩⟩
  exact h1.imp (fun h1 => (h.al_and he (h.al_mem he) h1).mono fun u hu => (key u hu.1).1 hu.2)
    fun h1 => (h.al_and he (h.al_mem he) h1).mono fun u (hu : _ ∧ ¬ _) h2 => hu.2 ((key u hu.1).2 h2)

theorem los_formula {k : ℕ} {φ : L.BoundedFormula Empty k} (hφ : IsDelta0 φ) : ∀ {c : Fin k → V}, (∀ i, c i ∈ Fun M B) → ∀ {e : V}, e ∈ C →
    ((φ.Realize Empty.elim fun i => app v (opair (c i) e)) → Al E P e fun u => φ.Realize Empty.elim fun i => app (c i) u) ∧
    ((¬ φ.Realize Empty.elim fun i => app v (opair (c i) e)) → Al E P e fun u => ¬ φ.Realize Empty.elim fun i => app (c i) u) := by
  induction hφ with
  | falsum => exact fun _ _ he => ⟨fun h1 => h1.elim, fun _ => (h.al_mem he).mono fun _ _ h1 => h1⟩
  | equal s t =>
    intro c hc e he
    obtain ⟨i, rfl⟩ := exists_eq_var s
    obtain ⟨j, rfl⟩ := exists_eq_var t
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr]
    rw [h.eq_iff_al hU (hc i) (hc j) he]
    exact ⟨id, fun h1 => (h.em_eq_al (hc i) (hc j) he).resolve_left h1⟩
  | mem s t =>
    intro c hc e he
    obtain ⟨i, rfl⟩ := exists_eq_var s
    obtain ⟨j, rfl⟩ := exists_eq_var t
    simp only [realize_memF, Term.realize_var, Sum.elim_inr]
    rw [h.mem_iff_al hU (hc i) (hc j) he]
    exact ⟨id, fun h1 => (h.em_mem_al (hc i) (hc j) he).resolve_left h1⟩
  | @imp _ φ ψ _ _ ih₁ ih₂ =>
    intro c hc e he
    simp only [BoundedFormula.realize_imp]
    refine ⟨fun h1 => ?_, fun h1 => ?_⟩
    · by_cases h2 : φ.Realize Empty.elim fun i => app v (opair (c i) e)
      · exact ((ih₂ hc he).1 (h1 h2)).mono fun _ h3 _ => h3
      · exact ((ih₁ hc he).2 h2).mono fun _ h3 h4 => (h3 h4).elim
    · push Not at h1
      exact (h.al_and he ((ih₁ hc he).1 h1.1) ((ih₂ hc he).2 h1.2)).mono fun _ h3 h4 => h3.2 (h4 h3.1)
  | @ball k i φ hφ ih =>
    intro c hc e he
    have h0 : ∀ (d : Fin k → V), BoundedFormula.Realize (∀' ((Term.var (Sum.inr (Fin.last k)) ∈' Term.var (Sum.inr i.castSucc)) ⟹ φ)) Empty.elim d ↔
        ∀ x, x ∈ d i → φ.Realize Empty.elim (Fin.snoc d x) := fun d => by
      rw [BoundedFormula.realize_all]; simp
    simp only [h0]
    constructor
    · intro h1
      obtain ⟨Q, hQ, hBQ, hcQ, hv⟩ := h.exists_lvl_values hc
      have hD : D0 fun A (d : Fin (k + 1 + 2) → A) => ∃ w : Fin k → A, (∀ j, w j ∈ d (Fin.last k).castSucc.castSucc ∧
          w j = app (d j.castSucc.castSucc.castSucc) (d (Fin.last (k + 1)).castSucc)) ∧
          ((∃ t, t ∈ d (Fin.last k).castSucc.castSucc ∧ (t ∈ w i ∧ ¬ φ.Realize Empty.elim (Fin.snoc w t))) →
            d (Fin.last _) ∈ w i ∧ ¬ φ.Realize Empty.elim (Fin.snoc w (d (Fin.last _)))) := by
        have h2 : ∀ {m : ℕ} {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} {f : ∀ A : ZModel.{u}, (Fin m → A) → A}, (∀ i, Vr (t i)) → Vr f →
            D0 fun A c => φ.Realize Empty.elim (Fin.snoc (fun i => t i A c) (f A c)) := fun {m t f} ht hf => by
          refine ((D0.subst (P := fun A c => φ.Realize Empty.elim c) ⟨φ, hφ, fun _ _ => Iff.rfl⟩ (t := Fin.snoc t f)
            (Fin.lastCases (by simpa using hf) fun i => by simpa using ht i))).congr fun A c => ?_
          refine iff_of_eq (congrArg _ (funext fun i => ?_))
          refine Fin.lastCases (by simp) (fun i => by simp) i
        refine D0.values (P := fun A d w => (∃ t, t ∈ d (Fin.last k).castSucc.castSucc ∧ (t ∈ w i ∧ ¬ φ.Realize Empty.elim (Fin.snoc w t))) →
            d (Fin.last _) ∈ w i ∧ ¬ φ.Realize Empty.elim (Fin.snoc w (d (Fin.last _)))) (f := fun j A d => d j.castSucc.castSucc.castSucc)
            (Q := fun A d => d (Fin.last k).castSucc.castSucc) (x := fun A d => d (Fin.last (k + 1)).castSucc)
          (.imp (.bex ⟨_, fun _ _ => rfl⟩ (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨(Fin.natAdd _ i).castSucc, fun _ _ => rfl⟩)
            (.not (h2 (fun j => ⟨(Fin.natAdd _ j).castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩))))
            (.and (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.not (h2 (fun j => ⟨Fin.natAdd _ j, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩))))
          (fun j => ⟨_, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
      obtain ⟨d, hd, hd1, hd2⟩ := h.mdl.exists_fun hD (c := (Fin.snoc c Q : Fin (k + 1) → V))
        (Fin.lastCases (by simpa using hQ.mem) fun i => by simpa using (mem_Fun.1 (hc i)).1) h.B_mem hQ.mem fun u hu => by
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          by_cases h2 : ∃ t, t ∈ Q ∧ (t ∈ app (c i) u ∧ ¬ φ.Realize Empty.elim (Fin.snoc (fun j => app (c j) u) t : Fin (k + 1) → V))
          · obtain ⟨t, ht, ht'⟩ := h2
            exact ⟨t, ht, fun j => app (c j) u, fun j => ⟨hv j u hu, rfl⟩, fun _ => ht'⟩
          · exact ⟨∅, hQ.empty_mem, fun j => app (c j) u, fun j => ⟨hv j u hu, rfl⟩, fun h3 => (h2 h3).elim⟩
      have hdF : d ∈ Fun M B := mem_Fun.2 ⟨hd, hd1.isFn⟩
      have hd3 : ∀ u, u ∈ B → ∀ t, t ∈ app (c i) u → ¬ φ.Realize Empty.elim (Fin.snoc (fun j => app (c j) u) t : Fin (k + 1) → V) →
          app d u ∈ app (c i) u ∧ ¬ φ.Realize Empty.elim (Fin.snoc (fun j => app (c j) u) (app d u) : Fin (k + 1) → V) := fun u hu t ht ht' => by
        obtain ⟨w, hw, h2⟩ := hd2 u hu
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hw h2
        obtain rfl : w = fun j => app (c j) u := funext fun j => (hw j).2
        exact h2 ⟨t, hQ.trans _ (hv i u hu) t ht, ht, ht'⟩
      rcases h.em_mem_al hdF (hc i) he with h2 | h2
      · have h3 := h1 _ ((h.mem_iff_al hU hdF (hc i) he).2 h2)
        have h4 := (ih (c := Fin.snoc c d) (Fin.lastCases (by simpa using hdF) fun i => by simpa using hc i) he).1 (by
          convert h3 using 1
          refine funext fun j => ?_
          refine Fin.lastCases (by simp) (fun j => by simp) j)
        refine (h.al_and he (h.al_mem he) h4).mono fun u ⟨hu, h5⟩ t ht => by_contra fun h6 => (hd3 u hu t ht h6).2 ?_
        convert h5 using 1
        refine funext fun j => ?_
        refine Fin.lastCases (by simp) (fun j => by simp) j
      · exact (h.al_and he (h.al_mem he) h2).mono fun u ⟨hu, h5⟩ t ht => by_contra fun h6 => h5 (hd3 u hu t ht h6).1
    · intro h1
      push Not at h1
      obtain ⟨x, hx, h1⟩ := h1
      obtain ⟨g, hg, b, hb, rfl⟩ := hU.surj x (hU.trans _ (hU.func.app_mem (opair_mem_prod.2 ⟨hc i, he⟩)) x hx)
      have hz := h.twC he hb
      have h2 : ∀ {f : V}, f ∈ Fun M B → app v (opair (cmpA B f ∅) (tw e b)) = app v (opair f e) := fun hf => by
        rw [h.app_cmpA hU hf hz empty_mem_omega, app_tw_zero]
      have h3 : app v (opair (cmpA B g (succ ∅)) (tw e b)) = app v (opair g b) := by rw [h.app_cmpA hU hg hz one_mem_omega, app_tw_one]
      have h4 := (h.mem_iff_al hU (h.cmpA_mem hg one_mem_omega) (h.cmpA_mem (hc i) empty_mem_omega) hz).1 (by rwa [h2 (hc i), h3])
      have h5 := (ih (c := Fin.snoc (fun j => cmpA B (c j) ∅) (cmpA B g (succ ∅)))
        (Fin.lastCases (by simpa using h.cmpA_mem hg one_mem_omega) fun i => by simpa using h.cmpA_mem (hc i) empty_mem_omega) hz).2 (by
          convert h1 using 2
          refine funext fun j => ?_
          refine Fin.lastCases (by simpa using h3) (fun j => by simpa using h2 (hc j)) j)
      have h6 := h.al_app hz empty_mem_omega (p := fun u => ¬ ∀ x, x ∈ app (c i) u → φ.Realize Empty.elim (Fin.snoc (fun j => app (c j) u) x : Fin (k + 1) → V))
      rw [app_tw_zero] at h6
      refine h6.2 ((h.al_and hz (h.al_mem hz) (h.al_and hz h4 h5)).mono fun u ⟨hu, h7, h8⟩ h9 => h8 ?_)
      rw [SetModel.app_cmpA hu, SetModel.app_cmpA hu] at h7
      convert h9 _ h7 using 1
      refine funext fun j => ?_
      refine Fin.lastCases (by simp [SetModel.app_cmpA hu]) (fun j => by simp [SetModel.app_cmpA hu]) j

/-- **Łoś's theorem** for bounded formulas. -/
theorem los {k : ℕ} {p : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hp : D0 p) {c : Fin k → V} (hc : ∀ i, c i ∈ Fun M B) {e : V} (he : e ∈ C) :
    p ⟨V⟩ (fun i => app v (opair (c i) e)) ↔ Al E P e fun u => p ⟨V⟩ fun i => app (c i) u := by
  obtain ⟨φ, hφ, h1⟩ := hp
  simp only [h1]
  obtain ⟨h2, h3⟩ := h.los_formula hU hφ hc he
  exact ⟨h2, fun h4 => by_contra fun h5 => h.not_al_and_not he h4 (h3 h5)⟩

/-- Finitely many elements of the ultrapower are represented by functions together with one element of the support. -/
theorem exists_common {k : ℕ} {x : Fin k → V} (hx : ∀ i, x i ∈ N) :
    ∃ e, e ∈ C ∧ ∃ c : Fin k → V, (∀ i, c i ∈ Fun M B) ∧ ∀ i, x i = app v (opair (c i) e) := by
  choose f hf a ha h1 using fun i => hU.surj _ (hx i)
  refine ⟨vc a, h.vcC ha, fun i => cmpA B (f i) (num i), fun i => h.cmpA_mem (hf i) (num_mem_omega _), fun i => ?_⟩
  rw [h.app_cmpA hU (hf i) (h.vcC ha) (num_mem_omega _), app_vc, h1]

end

end UltCtx

end ZFC

end SetModel
