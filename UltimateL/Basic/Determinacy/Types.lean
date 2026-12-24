module

public import UltimateL.Basic.Determinacy.RealizedCopies
public import UltimateL.Basic.SetTheory.Lift

/-!
# Types of elements in the levels of a model

For a level `Q`, a set `K` and an element `a` of `Q`, the type `Tp K Q a` consists of the pairs `⟨c, p⟩ ∈ K` such that the formula with the code `c` holds in
`Q` for `p` and `a`. The parameters are coded as nested pairs (`nst`).

* `exists_code_of_D0`: a bounded formula about `Q`, about elements of `K` and about the components of `a` is decided by the type (`Tp_iff`).
* `TpW`: the definition of the type by a bounded formula (`tpW_iff`).
* `nx M Q`: the least level of `M` that contains the level `Q`.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 3.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Nested pairs -/

section Tup

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The elements `c 0, …, c (k - 1)`, coded as nested pairs. -/
noncomputable def nst : ∀ {k : ℕ}, (Fin k → V) → V
  | 0, _ => ∅
  | _ + 1, c => opair (c 0) (nst fun i => c i.succ)

theorem nst_mem {X : V} (h0 : ∅ ∈ X) (hp : ∀ x, x ∈ X → ∀ y, y ∈ X → opair x y ∈ X) : ∀ {k : ℕ} {c : Fin k → V}, (∀ i, c i ∈ X) → nst c ∈ X
  | 0, _, _ => h0
  | _ + 1, _, h => hp _ (h 0) _ (nst_mem h0 hp fun i => h i.succ)

/-- The components of a nested pair can be used in bounded formulas. -/
theorem D0.unpack : ∀ {k n N : ℕ} {P : ∀ A : ZModel.{u}, (Fin N → A) → Prop} (_ : D0 P) (g : Fin N → Fin n ⊕ Fin k),
    ∃ P' : ∀ A : ZModel.{u}, (Fin (n + 1) → A) → Prop, D0 P' ∧ ∀ (c : Fin n → V) (e : Fin k → V), P' ⟨V⟩ (Fin.snoc c (nst e)) ↔ P ⟨V⟩ fun i => Sum.elim c e (g i)
  | 0, n, N, P, hP, g => by
    refine ⟨fun A c => P A fun i => (g i).elim (fun j => c j.castSucc) (fun j => j.elim0), hP.subst (t := fun i A c => (g i).elim (fun j => c j.castSucc) fun j => j.elim0) fun i => ?_,
      fun c e => iff_of_eq (congrArg _ (funext fun i => ?_))⟩
    · rcases h : g i with j | j
      · exact ⟨j.castSucc, fun _ _ => rfl⟩
      · exact j.elim0
    · rcases g i with j | j
      · simp
      · exact j.elim0
  | k + 1, n, N, P, hP, g => by
    let g' : Fin N → Fin (n + 1) ⊕ Fin k := fun i => (g i).elim (fun j => .inl j.castSucc) fun j => Fin.cases (.inl (Fin.last n)) (fun j => .inr j) j
    obtain ⟨P', hP', h⟩ := D0.unpack hP g'
    refine ⟨fun A c => ∃ t, t ∈ c (Fin.last n) ∧ ∃ x, x ∈ t ∧ ∃ r, r ∈ t ∧ c (Fin.last n) = opair x r ∧ P' A (Fin.snoc (Fin.snoc (fun i : Fin n => c i.castSucc) x : Fin (n + 1) → A) r),
      .bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
        (hP'.snoc₂ (fun i => ⟨i.castSucc.castSucc.castSucc.castSucc, fun _ _ => rfl⟩) ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))), fun c e => ?_⟩
    have h1 : (fun i => Sum.elim (Fin.snoc c (e 0) : Fin (n + 1) → V) (fun i => e i.succ) (g' i)) = fun i => Sum.elim c e (g i) := funext fun i => by
      simp only [g']
      rcases g i with j | j
      · simp
      · refine Fin.cases (by simp) (fun j => by simp) j
    have h2 := h (Fin.snoc c (e 0)) fun i => e i.succ
    rw [h1] at h2
    rw [← h2]
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
    constructor
    · rintro ⟨t, -, x, -, r, -, h3, h4⟩
      obtain ⟨rfl, rfl⟩ := opair_inj.1 (show opair (e 0) (nst fun i => e i.succ) = opair x r from h3)
      exact h4
    · exact fun h3 => ⟨upair (e 0) (nst fun i => e i.succ), by simp [nst, opair], _, by simp, _, by simp, rfl, h3⟩

end Tup

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-! ### Types -/

/-- The value of a variable of a formula: the level `Q`, one of the parameters `x`, or one of the components `e`. -/
def tval {k m : ℕ} (Q : V) (x : Fin k → V) (e : Fin m → V) : Option (Fin k ⊕ Fin m) → V := fun o => o.elim Q (Sum.elim x e)

/-- A bounded formula about `Q` and the components of `p` and `a` is a first-order formula about `p` and `a` in `Q`. -/
theorem exists_code_of_D0 {N k m : ℕ} {P : ∀ A : ZModel.{u}, (Fin N → A) → Prop} (hP : D0 P) (g : Fin N → Option (Fin k ⊕ Fin m)) :
    ∃ c : V, c ∈ Vs (omega : V) ∧ ∀ (Q : V) (x : Fin k → V) (e : Fin m → V), IsTrans Q → nst x ∈ Q → nst e ∈ Q →
      (snoc (snoc ∅ (nst x)) (nst e) ∈ Sat Q c ↔ P ⟨V⟩ fun i => tval Q x e (g i)) := by
  obtain ⟨P₁, hP₁, h1⟩ := D0.unpack (V := V) (n := m + 1) (k := k) hP fun i => (g i).elim (.inl (Fin.last m)) (Sum.elim .inr fun j => .inl j.castSucc)
  obtain ⟨P₂, hP₂, h2⟩ := D0.unpack (V := V) (n := 2) (k := m) hP₁
    (Fin.snoc (Fin.snoc (fun j => .inr j) (.inl 0) : Fin (m + 1) → Fin 2 ⊕ Fin m) (.inl 1) : Fin (m + 1 + 1) → Fin 2 ⊕ Fin m)
  have hP₃ : D0 fun A (c : Fin 3 → A) => P₂ A ![c 2, c 0, c 1] := (hP₂.subst (t := ![fun _ c => c 2, fun _ c => c 0, fun _ c => c 1]) fun i => by
    fin_cases i <;> exact ⟨_, fun _ _ => rfl⟩).congr fun A c => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨ψ, hψ⟩ := D0.exists_rel (V := V) (k := 2) hP₃
  refine ⟨code ψ.all, code_mem_Vs _, fun Q x e hQ hx he => ?_⟩
  have h3 : snoc (snoc ∅ (nst x)) (nst e) = sq ![nst x, nst e] := rfl
  have hc : ∀ i, (![nst x, nst e] : Fin 2 → V) i ∈ Q := forall_vecCons hx (forall_vecCons he forall_vecEmpty)
  rw [h3, sq_mem_Sat _ hc]
  have h4 : P₂ ⟨V⟩ ![Q, nst x, nst e] ↔ P ⟨V⟩ fun i => tval Q x e (g i) := by
    have h5 := h2 ![Q, nst x] e
    have h6 := h1 (Fin.snoc e Q) x
    refine (iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))).trans (h5.trans ((iff_of_eq (congrArg _ (funext fun i => ?_))).trans (h6.trans
      (iff_of_eq (congrArg _ (funext fun i => ?_))))))
    · refine Fin.lastCases (by simp) (fun i => ?_) i
      exact Fin.lastCases (by simp) (fun i => by simp) i
    · rcases g i with _ | j | j <;> simp [tval]
  rw [← h4]
  have h7 : ∀ z, z ∈ Q → (P₂ ⟨V⟩ ![Q, nst x, nst e] ↔ RIn Q ψ (Fin.snoc ![nst x, nst e] z)) := fun z hz =>
    (iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))).trans (hψ Q hQ ![nst x, nst e] hc z hz)
  exact ⟨fun h => (h7 _ hx).2 (h _ hx), fun h z hz => (h7 z hz).1 h⟩

/-- The type of `a` in `Q`, for the parameters in `K`. -/
noncomputable def Tp (K Q a : V) : V := sep K fun z => ∃ c p, z = opair c p ∧ c ∈ Vs (omega : V) ∧ snoc (snoc ∅ p) a ∈ Sat Q c

@[defn] protected theorem DT.Tp {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) : DT fun c => Tp (f c) (g c) (h c) := by
  unfold SetModel.Tp; prove_def

theorem Tp_subset (K Q a : V) : Tp K Q a ⊆ K := fun _ h => ((mem_sep).1 h).1

theorem opair_mem_Tp {K Q a c p : V} (h : opair c p ∈ K) : opair c p ∈ Tp K Q a ↔ c ∈ Vs (omega : V) ∧ snoc (snoc ∅ p) a ∈ Sat Q c := by
  rw [Tp, mem_sep, and_iff_right h]
  constructor
  · rintro ⟨c', p', h1, h2⟩
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h1
    exact h2
  · exact fun h1 => ⟨c, p, rfl, h1⟩

theorem Tp_inter {K K' Q a : V} (h : K ⊆ K') : Tp K' Q a ∩ K = Tp K Q a := SetModel.ext fun z => by
  rw [mem_inter, Tp, Tp, mem_sep, mem_sep]
  exact ⟨fun h1 => ⟨h1.2, h1.1.2⟩, fun h1 => ⟨⟨h _ h1.1, h1.2⟩, h1.1⟩⟩

/-- Types over a set decide the types over its subsets. -/
theorem Tp_eq_of_subset {K K' Q Q' a a' : V} (h : K ⊆ K') (h1 : Tp K' Q a = Tp K' Q' a') : Tp K Q a = Tp K Q' a' := by rw [← Tp_inter h, h1, Tp_inter h]

/-- `K` is a set of parameters for types. -/
structure IsPar (K : V) : Prop where
  codes : Vs omega ⊆ K
  pair : ∀ x, x ∈ K → ∀ y, y ∈ K → opair x y ∈ K

theorem IsPar.empty_mem {K : V} (h : IsPar K) : ∅ ∈ K := h.codes _ (omega_subset_Vs empty_mem_omega)

theorem IsLvl.isPar {M Q : V} (h : IsLvl M Q) : IsPar Q := ⟨h.trans _ h.codes, fun _ hx _ hy => h.opair_mem hx hy⟩

/-- **Equal types satisfy the same bounded formulas.** -/
theorem Tp_iff {N k m : ℕ} {P : ∀ A : ZModel.{u}, (Fin N → A) → Prop} (hP : D0 P) (g : Fin N → Option (Fin k ⊕ Fin m)) {K Q Q' : V} {x : Fin k → V}
    {e e' : Fin m → V} (h : Tp K Q (nst e) = Tp K Q' (nst e')) (hK : IsPar K) (hx : ∀ i, x i ∈ K) (hQ : IsTrans Q) (hQ' : IsTrans Q') (hKQ : K ⊆ Q) (hKQ' : K ⊆ Q')
    (he : nst e ∈ Q) (he' : nst e' ∈ Q') : (P ⟨V⟩ fun i => tval Q x e (g i)) ↔ P ⟨V⟩ fun i => tval Q' x e' (g i) := by
  obtain ⟨c, hc, h1⟩ := exists_code_of_D0 (V := V) hP g
  have hxK := nst_mem hK.empty_mem hK.pair hx
  have hcK := hK.pair _ (hK.codes _ hc) _ hxK
  rw [← h1 Q x e hQ (hKQ _ hxK) he, ← h1 Q' x e' hQ' (hKQ' _ hxK) he']
  have h2 := opair_mem_Tp (Q := Q) (a := nst e) hcK
  have h3 := opair_mem_Tp (Q := Q') (a := nst e') hcK
  rw [and_iff_right hc] at h2 h3
  rw [← h2, h, h3]

/-! ### Types as bounded formulas -/

/-- `z ∈ K` is a pair `⟨c, p⟩` such that the formula `c` holds for `p` and `a`. The sets `F` and `S` are the finite sequences and the satisfaction relation. -/
def TpM (o W F S a z : V) : Prop := ∃ t, t ∈ z ∧ ∃ c, c ∈ t ∧ ∃ p, p ∈ t ∧ z = opair c p ∧ c ∈ W ∧
  ∃ e, e ∈ F ∧ (∀ y, y ∉ e) ∧ ∃ r, r ∈ F ∧ SnocW o r e p ∧ ∃ s, s ∈ F ∧ SnocW o s r a ∧ s ∈ app S c

/-- The definition of `u = Tp K Q a`, with bounded quantifiers, when `Q` is a level of `M`. -/
def TpW (o W M K Q a u : V) : Prop := ∃ n₀, n₀ ∈ o ∧ ∃ n₁, n₁ ∈ o ∧ ∃ n₂, n₂ ∈ o ∧ ∃ n₃, n₃ ∈ o ∧ ∃ F, F ∈ M ∧ ∃ S, S ∈ M ∧
  NumW n₀ n₁ n₂ n₃ ∧ SeqW o Q F ∧ SatW n₀ n₁ n₂ n₃ o W Q F S ∧ (∀ z, z ∈ u → z ∈ K) ∧ ∀ z, z ∈ K → (z ∈ u ↔ TpM o W F S a z)

theorem tpM_iff {Q a z : V} (hz : z ∈ Q) (hQ : IsTrans Q) (ha : a ∈ Q) :
    TpM omega (Vs omega) (FinSeq Q) (SatF Q) a z ↔ ∃ c p, z = opair c p ∧ c ∈ Vs (omega : V) ∧ snoc (snoc ∅ p) a ∈ Sat Q c := by
  have he : (∅ : V) ∈ FinSeq Q := mem_FinSeq.2 ⟨∅, empty_mem_omega, fun p hp => (notMem_empty p hp).elim, fun p hp => (notMem_empty p hp).elim⟩
  constructor
  · rintro ⟨t, ht, c, -, p, hp, rfl, hc, e, -, h1, r, -, h2, s, -, h3, h4⟩
    obtain rfl := eq_empty_iff.2 h1
    obtain rfl := (snocW_iff he).1 h2
    obtain rfl := (snocW_iff (snoc_mem_FinSeq he (hQ _ (hQ _ hz _ ht) _ hp))).1 h3
    rw [app_SatF hc] at h4
    exact ⟨c, p, rfl, hc, h4⟩
  · rintro ⟨c, p, rfl, hc, h4⟩
    have hp : p ∈ Q := hQ _ (hQ _ hz (upair c p) (by simp [opair])) _ (by simp)
    have hr := snoc_mem_FinSeq he hp
    exact ⟨upair c p, by simp [opair], c, by simp, p, by simp, rfl, hc, ∅, he, fun y => notMem_empty y, _, hr, (snocW_iff he).2 rfl, _, snoc_mem_FinSeq hr ha,
      (snocW_iff hr).2 rfl, by rwa [app_SatF hc]⟩

theorem tpW_iff {M K Q a u : V} (h : IsLvl M Q) (hK : K ⊆ Q) (ha : a ∈ Q) : TpW omega (Vs omega) M K Q a u ↔ u = Tp K Q a := by
  have h0 := empty_mem_omega (V := V)
  have h2 := succ_mem_omega (succ_mem_omega h0)
  have key : (∀ z, z ∈ u → z ∈ K) ∧ (∀ z, z ∈ K → (z ∈ u ↔ TpM omega (Vs omega) (FinSeq Q) (SatF Q) a z)) ↔ u = Tp K Q a := by
    constructor
    · rintro ⟨h1, h3⟩
      refine SetModel.ext fun z => ?_
      rw [Tp, mem_sep]
      exact ⟨fun h4 => ⟨h1 z h4, (tpM_iff (hK _ (h1 z h4)) h.trans ha).1 ((h3 z (h1 z h4)).1 h4)⟩,
        fun h4 => (h3 z h4.1).2 ((tpM_iff (hK _ h4.1) h.trans ha).2 h4.2)⟩
    · rintro rfl
      refine ⟨Tp_subset _ _ _, fun z hz => ?_⟩
      rw [tpM_iff (hK _ hz) h.trans ha, Tp, mem_sep, and_iff_right hz]
  constructor
  · rintro ⟨n₀, -, n₁, -, n₂, -, n₃, -, F, -, S, -, h3, h4, h5, h6⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := numW_iff.1 h3
    obtain rfl := seqW_iff.1 h4
    obtain rfl := (satW_iff h.empty_mem).1 h5
    exact key.1 h6
  · intro h3
    exact ⟨_, h0, _, succ_mem_omega h0, _, h2, _, succ_mem_omega h2, _, h.finSeq, _, h.sat, numW_iff.2 ⟨rfl, rfl, rfl, rfl⟩, seqW_iff.2 rfl,
      (satW_iff h.empty_mem).2 rfl, key.2 h3⟩

namespace D0

variable {f₀ f₁ f₂ f₃ f₄ f₅ f₆ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) (h₅ : Vr f₅) (h₆ : Vr f₆)

include h₀ h₁ h₂ h₃ h₄ h₅ in
theorem tpM : D0 fun A c => TpM (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) := by
  unfold SetModel.TpM
  exact .bex h₅ (.bex ⟨_, fun _ _ => rfl⟩ (.bex ⟨_, fun _ _ => rfl⟩ (.and (.isOpair h₅.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.and
    (.mem ⟨_, fun _ _ => rfl⟩ h₁.init.init.init) (.bex h₂.init.init.init (.and (.isEmpty ⟨_, fun _ _ => rfl⟩) (.bex h₂.init.init.init.init (.and
      (.snocW h₀.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.bex h₂.init.init.init.init.init (.and
        (.snocW h₀.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₄.init.init.init.init.init.init)
        (.memApp h₃.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)))))))))))

include h₀ h₁ h₂ h₃ h₄ h₅ h₆ in
theorem tpW : D0 fun A c => TpW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) (f₅ A c) (f₆ A c) := by
  unfold SetModel.TpW
  exact .bex h₀ (.bex h₀.init (.bex h₀.init.init (.bex h₀.init.init.init (.bex h₂.init.init.init.init (.bex h₂.init.init.init.init.init (.and
    (.numW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.and
    (.seqW h₀.init.init.init.init.init.init h₄.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩) (.and
    (.satW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₀.init.init.init.init.init.init h₁.init.init.init.init.init.init
      h₄.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (.and
    (.subset h₆.init.init.init.init.init.init h₃.init.init.init.init.init.init)
    (.ball h₃.init.init.init.init.init.init (.iff (.mem ⟨_, fun _ _ => rfl⟩ h₆.init.init.init.init.init.init.init)
      (.tpM h₀.init.init.init.init.init.init.init h₁.init.init.init.init.init.init.init ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ h₅.init.init.init.init.init.init.init
        ⟨_, fun _ _ => rfl⟩))))))))))))

end D0

/-! ### The next level -/

/-- `Q'` is the least level of `M` that contains `Q`. -/
def NxW (o W M Q Q' : V) : Prop := LvD o W M Q' ∧ Q ∈ Q' ∧ ∀ X, X ∈ Q' → LvD o W M X → Q ∉ X

theorem D0.nxW {f₀ f₁ f₂ f₃ f₄ : ∀ A : ZModel.{u}, (Fin n → A) → A} (h₀ : Vr f₀) (h₁ : Vr f₁) (h₂ : Vr f₂) (h₃ : Vr f₃) (h₄ : Vr f₄) :
    D0 fun A c => NxW (f₀ A c) (f₁ A c) (f₂ A c) (f₃ A c) (f₄ A c) :=
  .and (.lvD h₀ h₁ h₂ h₄) (.and (.mem h₃ h₄) (.ball h₄ (.imp (.lvD h₀.init h₁.init h₂.init ⟨_, fun _ _ => rfl⟩) (.not (.mem h₃.init ⟨_, fun _ _ => rfl⟩)))))

/-- The least level of `M` that contains `Q`. -/
noncomputable def nx (M Q : V) : V := sep M fun x => ∀ Q', IsLvl M Q' → Q ∈ Q' → x ∈ Q'

@[defn] protected theorem DT.nx {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => nx (f c) (g c) := by unfold SetModel.nx; prove_def

/-- The levels of a transitive set are linearly ordered. -/
theorem IsLvl.trichotomy {M Q Q' : V} (hM : IsTrans M) (h : IsLvl M Q) (h' : IsLvl M Q') : Q ∈ Q' ∨ Q = Q' ∨ Q' ∈ Q := by
  rcases (isOrd_rk Q).trichotomy (isOrd_rk Q') with h1 | h1 | h1
  · exact .inl ((h'.mem_iff_rk hM h.mem).2 h1)
  · exact .inr (.inl (by rw [h.eq_inter hM, h'.eq_inter hM, h1]))
  · exact .inr (.inr ((h.mem_iff_rk hM h'.mem).2 h1))

theorem nxW_nx {M Q : V} (hM : IsMdl M) (hQ : Q ∈ M) : NxW omega (Vs omega) M Q (nx M Q) := by
  obtain ⟨Q₁, h1, h2⟩ := hM.lvl Q hQ
  obtain ⟨Q₂, h3, h4⟩ := IsZ.foundation (sep M fun X => IsLvl M X ∧ Q ∈ X) ⟨Q₁, (mem_sep).2 ⟨h1.mem, h1, h2⟩⟩
  obtain ⟨h5, h6, h7⟩ := (mem_sep).1 h3
  have h8 : nx M Q = Q₂ := SetModel.ext fun x => by
    rw [nx, mem_sep]
    refine ⟨fun h8 => h8.2 _ h6 h7, fun h8 => ⟨hM.trans _ h5 _ h8, fun X hX hX' => ?_⟩⟩
    rcases h6.trichotomy hM.trans hX with h9 | rfl | h9
    · exact hX.trans _ h9 _ h8
    · exact h8
    · exact (h4 X h9 ((mem_sep).2 ⟨hX.mem, hX, hX'⟩)).elim
  rw [h8]
  exact ⟨h6, h7, fun X hX hX' hXQ => h4 X hX ((mem_sep).2 ⟨hM.trans _ h5 _ hX, hX', hXQ⟩)⟩

theorem nxW_iff {M Q Q' : V} (hM : IsMdl M) (hQ : Q ∈ M) : NxW omega (Vs omega) M Q Q' ↔ Q' = nx M Q := by
  obtain ⟨h1, h2, h3⟩ := nxW_nx hM hQ
  refine ⟨fun ⟨h4, h5, h6⟩ => ?_, fun h4 => h4 ▸ ⟨h1, h2, h3⟩⟩
  rcases IsLvl.trichotomy hM.trans h4 h1 with h7 | h7 | h7
  · exact (h3 _ h7 h4 h5).elim
  · exact h7
  · exact (h6 _ h7 h1 h2).elim

/-- The next level is the same for a level `L` of `M` that contains it. -/
theorem nxW_iff_of_mem {M L Q Q' : V} (hM : IsTrans M) (hL : IsLvl M L) (hQ' : Q' ∈ L) :
    NxW omega (Vs omega) L Q Q' ↔ NxW omega (Vs omega) M Q Q' := by
  have h1 : ∀ {X}, X ∈ L → (LvD omega (Vs omega) L X ↔ LvD omega (Vs omega) M X) := fun hX => (IsLvl.iff_of_mem hM hL hX).symm
  rw [NxW, NxW, h1 hQ']
  exact and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun X => imp_congr_right fun hX => by rw [h1 (hL.trans _ hQ' _ hX)]

namespace IsMdl

variable {M : V} (h : IsMdl M)

include h

theorem isLvl_nx {Q : V} (hQ : Q ∈ M) : IsLvl M (nx M Q) := (nxW_nx h hQ).1

theorem mem_nx {Q : V} (hQ : Q ∈ M) : Q ∈ nx M Q := (nxW_nx h hQ).2.1

theorem nx_mem {Q : V} (hQ : Q ∈ M) : nx M Q ∈ M := (h.isLvl_nx hQ).mem

omit h in
theorem nx_subset {Q X : V} (hX : IsLvl M X) (hQ : Q ∈ X) : nx M Q ⊆ X := fun _ hz => ((mem_sep).1 hz).2 X hX hQ

end IsMdl

/-- An elementary map preserves next levels. -/
theorem PEmb.map_nx {j M N Q : V} (h : PEmb j M M N) (hM : IsMdl M) (hN : IsMdl N) (hQ : Q ∈ M) : app j (nx M Q) = nx N (app j Q) := by
  obtain ⟨L, hL, hL', h1⟩ := h.exists_lvl (c := ![Q, nx M Q]) (forall_vecCons hQ (forall_vecCons (hM.nx_mem hQ) forall_vecEmpty))
  have h2 := h.dom.nat
  have h3 := h.dom.codes
  have h4 := (h.d0 (p := fun _ c => NxW (c 0) (c 1) (c 2) (c 3) (c 4)) (.nxW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (c := ![omega, Vs omega, L, Q, nx M Q]) (forall_vecCons h2 (forall_vecCons h3 (forall_vecCons hL (forall_vecCons hQ (forall_vecCons (hM.nx_mem hQ) forall_vecEmpty)))))).2
      ((nxW_iff_of_mem hM.trans hL' (h1 1)).2 (nxW_nx hM hQ))
  change NxW (app j omega) (app j (Vs omega)) (app j L) (app j Q) (app j (nx M Q)) at h4
  rw [h.nat, h.codes] at h4
  have h5 := (nxW_iff_of_mem hN.trans (h.lvl L hL hL') ((h.d0 (p := fun _ c => c 0 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![nx M Q, L])
    (forall_vecCons (hM.nx_mem hQ) (forall_vecCons hL forall_vecEmpty))).2 (h1 1))).1 h4
  exact (nxW_iff hN (h.func.app_mem hQ)).1 h5

/-- An elementary map preserves types. -/
theorem PEmb.map_Tp {j M N K Q a : V} (h : PEmb j M M N) (hM : IsMdl M) (hN : IsTrans N) (hQ : IsLvl M Q) (hK : K ⊆ Q) (hKM : K ∈ M) (ha : a ∈ Q) (hu : Tp K Q a ∈ M) :
    app j (Tp K Q a) = Tp (app j K) (app j Q) (app j a) := by
  obtain ⟨L, hL, hL', h1⟩ := h.exists_lvl (c := ![Q]) (forall_vecCons hQ.mem forall_vecEmpty)
  have h2 := h.dom.nat
  have h3 := h.dom.codes
  have hQL := (IsLvl.iff_of_mem hM.trans hL' (h1 0)).1 hQ
  have haM := hM.trans _ hQ.mem _ ha
  have h4 := (h.d0 (p := fun _ c => TpW (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6)) (.tpW ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩
    ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![omega, Vs omega, L, K, Q, a, Tp K Q a]) (forall_vecCons h2 (forall_vecCons h3 (forall_vecCons hL
      (forall_vecCons hKM (forall_vecCons hQ.mem (forall_vecCons haM (forall_vecCons hu forall_vecEmpty)))))))).2 ((tpW_iff hQL hK ha).2 rfl)
  change TpW (app j omega) (app j (Vs omega)) (app j L) (app j K) (app j Q) (app j a) (app j (Tp K Q a)) at h4
  rw [h.nat, h.codes] at h4
  have h5 : ∀ {x y}, x ∈ M → y ∈ M → (app j x ∈ app j y ↔ x ∈ y) := fun {x y} hx hy =>
    h.d0 (p := fun _ c => c 0 ∈ c 1) (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![x, y]) (forall_vecCons hx (forall_vecCons hy forall_vecEmpty))
  have h6 := (h.d0 (p := fun _ c => ∀ x, x ∈ c 0 → x ∈ c 1) (.subset ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩) (c := ![K, Q])
    (forall_vecCons hKM (forall_vecCons hQ.mem forall_vecEmpty))).2 hK
  exact (tpW_iff ((IsLvl.iff_of_mem hN (h.lvl L hL hL') ((h5 hQ.mem hL).2 (h1 0))).1 (h.lvl _ hQ.mem hQ)) h6 ((h5 haM hQ.mem).2 ha)).1 h4

end SetModel
