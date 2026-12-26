module

public import UltimateL.Basic.Forcing.SymmetricChain
public import UltimateL.Basic.SetTheory.LeastLevel
public import UltimateL.Basic.StationaryTower.CaptureChain
public import UltimateL.Basic.UniversallyBaire.MissedSets
public import UltimateL.Basic.UniversallyBaire.TreeAbsoluteness

/-!
# A countable submodel and its hull by the traces of its sets

Let `δ_0 ≤ δ_1 ≤ …` be limit ordinals with the supremum `l > ω`, and `X` a countable elementary submodel of a transitive model `A` that captures the predense sets of the countable
towers at the `δ_n` (`exists_captureChain`). Let `Y` be the set of the values `F(X ∩ w)`, for the functions `F ∈ X` and the sets `w ∈ X ∩ V_l`. A `HullPair` consists of `X` and `Y`. The
collapses of `X` and `Y` are transitive models (`HullPair.cX`, `HullPair.cY`), and the inclusion of `X` in `Y` gives an elementary embedding of the first in the second (`HullPair.j`).

* `HullPair.gen`: the conditions `a ∈ X` of the tower at `δ_n` with `X ∩ ⋃a ∈ a` form a generic filter over the collapse of `X`. The sequence of these filters is `HullPair.g`.
* `HullPair.exists_ord_eq`, `HullPair.exists_cX_eq_cY`, `HullPair.cY_j_real`: the ordinals of the collapse of `X`, and its elements of rank below the image of `l`, belong to the collapse of
  `Y`; the embedding fixes the reals.
* `HullPair.exists_real_eq_ev`: each real of the collapse of `Y` belongs to the extension of the collapse of `X` by one of the filters.
* `HullPair.real_iff`, `HullPair.isChain`: if the sequence is strictly increasing, then the filters form a chain (`IsChain`), and the reals of the collapse of `Y` are the reals of this chain.
* `HullPair.proj_subset`, `HullPair.mem_j_iff`: the projection of a tree is contained in the projection of its image, and they have the same reals when the tree has a complement for the
  countable towers at the `δ_n`.
* `HullPair.exists_mem_proj`: if the trace of `X` on `V_{ρ+1}` is missed by the tree `T` (`missP`), then the projection of the image of `T` has a new real of the collapse of `Y`.
* `exists_hullPair`: hull pairs exist for the model `A = V_μ`, with `μ` inaccessible, when `δ` is a sequence of Woodin cardinals below `μ`. The parameter can be prescribed, and a condition of
  the first filter. `IsInacc.isZFC_Vs`: the level `V_μ` is a model of ZFC.

So the collapse of `Y` is the ultrapower of the collapse of `X` by the filters, but it is a set of the universe and no generic ultrapower is used.

## References

* J. R. Steel, *The derived model theorem*, Section 6.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

/-! ### Elementary submodels and uniform definitions -/

section Sub

variable {A : Type u} [L.Structure A] [IsZF A] {n : ℕ}

/-- The value of a function given by one formula in all models is the same in a model and in an elementary extension. -/
theorem UT.map_eq {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (e : W ↪ₑ[L] U)
    (c : Fin n → W) : e (f ⟨W⟩ c) = f ⟨U⟩ fun i => e (c i) := by
  have h := (UP.map_iff hf e (Fin.snoc c (f ⟨W⟩ c))).2 (by simp)
  have h2 : (Fin.init fun i => e ((Fin.snoc c (f ⟨W⟩ c) : Fin (n + 1) → W) i)) = fun i => e (c i) := funext fun i => by simp [Fin.init]
  rw [h2] at h
  simpa using h

@[defnu] protected theorem UT.col {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) : UT fun A c => col (f A c) (g A c) := by
  unfold SetModel.col; prove_up

/-- An elementary submodel is closed under a function given by one formula in all models. -/
theorem UT.mem_sub {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (M : L.ElementarySubstructure A) (c : Fin n → A) (hc : ∀ i, c i ∈ M) :
    f ⟨A⟩ c ∈ M := by
  have h := hf.map_eq (Sub.inc M) fun i => ⟨c i, hc i⟩
  exact h ▸ (f ⟨M⟩ _).2

end Sub

/-! ### Countable sets and functions -/

section Countable

variable {V : Type u} [L.Structure V] [IsZF V]

/-- The function `f` maps `ω` onto `S`. -/
def IsEnumOf (f S : V) : Prop := IsFunc f omega S ∧ ∀ z, z ∈ S → ∃ k, k ∈ (omega : V) ∧ app f k = z

/-- A nonempty countable set is the range of a sequence of type `ω`. -/
theorem exists_isEnumOf {S : V} (h : S ≼ᶜ omega) (hS : ∃ z, z ∈ S) : ∃ f, IsEnumOf f S := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨f, hf, h1⟩ := exists_fn_of_leC_ord isOrd_omega ⟨j, hj⟩ (R := fun k z => ∀ z', z' ∈ S → app j z' = k → z' = z) omega fun k _ => by
    by_cases h : ∃ z, z ∈ S ∧ app j z = k
    · obtain ⟨z, hz, rfl⟩ := h
      exact ⟨z, hz, fun z' hz' h => hj.2 _ _ hz' hz h⟩
    · obtain ⟨z, hz⟩ := hS
      exact ⟨z, hz, fun z' hz' h' => (h ⟨z', hz', h'⟩).elim⟩
  exact ⟨f, hf.isFunc fun k hk => (h1 k hk).1, fun z hz => ⟨_, hj.1.app_mem hz, ((h1 _ (hj.1.app_mem hz)).2 z hz rfl).symm⟩⟩

theorem IsFunc.mem_iff {f x y u : V} (hf : IsFunc f x y) : u ∈ f ↔ ∃ k, k ∈ x ∧ u = opair k (app f k) := by
  constructor
  · intro hu
    obtain ⟨k, m, hk, -, rfl⟩ := mem_prod.1 (hf.1 u hu)
    exact ⟨k, hk, by rw [(hf.opair_mem_iff hk).1 hu]⟩
  · rintro ⟨k, hk, rfl⟩; exact hf.opair_app_mem hk

/-- A sequence of conditions in which each one is below the one before is descending. -/
theorem le_of_desc {P R s n m : V} (hP : IsPoset P R) (hd : ∀ n, n ∈ (omega : V) → Le P R (app s (succ n)) (app s n)) (hn : n ∈ (omega : V)) (hm : m ∈ (omega : V)) (h : n ⊆ m) :
    Le P R (app s m) (app s n) := by
  refine omega_induction (P := fun m => n ⊆ m → Le P R (app s m) (app s n)) (by prove_def) (fun h => ?_) (fun m hm ih h => ?_) hm h
  · rw [show n = ∅ from eq_empty_iff.2 fun z hz => notMem_empty z (h z hz)]
    exact hP.refl (hd _ empty_mem_omega).2.1
  · rcases ((isOrd_of_mem_omega hn).subset_iff (isOrd_of_mem_omega hm).succ).1 h with h | rfl
    · exact hP.trans (hd m hm) (ih (((isOrd_of_mem_omega hn).mem_succ_iff (isOrd_of_mem_omega hm)).1 h))
    · exact hP.refl (hd m hm).1

theorem app_eq_of {f a b : V} (h : opair a b ∈ f) (h' : ∀ c, opair a c ∈ f → c = b) : app f a = b := ext fun z => by
  rw [mem_app]
  exact ⟨fun ⟨y, hy, hz⟩ => h' y hy ▸ hz, fun hz => ⟨b, h, hz⟩⟩

end Countable

/-! ### The pair of submodels -/

/-- The elementary submodels `X ⊆ Y` of a transitive model `A`, for a sequence `δ` of limit ordinals `δ_0 ≤ δ_1 ≤ …` with the supremum `l > ω`. The submodel `X` captures the predense sets of each countable tower
`ℚ_{<δ_n}` that belong to it, and the elements of `Y` are the values `F(X ∩ w)`, for `F ∈ X` and `w ∈ X ∩ V_l`. Here `i` is the inclusion of `A` in the model `V`, in which `X` and `Y` are countable
sets, and `tr w` is the trace `X ∩ w`. -/
structure HullPair {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] (i : EndEmb A V) (δ l : A) where
  /-- The submodel `X`. -/
  X : L.ElementarySubstructure A
  /-- The submodel `Y`. -/
  Y : L.ElementarySubstructure A
  /-- The set of the elements of `X`. -/
  x : V
  /-- The set of the elements of `Y`. -/
  y : V
  /-- The trace of `X` on a set. -/
  tr : A → A
  mem_x : ∀ {a}, i a ∈ x ↔ a ∈ X
  mem_y : ∀ {a}, i a ∈ y ↔ a ∈ Y
  of_mem_x : ∀ u, u ∈ x → ∃ a, u = i a
  of_mem_y : ∀ u, u ∈ y → ∃ a, u = i a
  ctbl_x : x ≼ᶜ omega
  ctbl_y : y ≼ᶜ omega
  le : ∀ {a}, a ∈ X → a ∈ Y
  δ_mem : δ ∈ X
  l_mem : l ∈ X
  lim : ∀ n, n ∈ (omega : A) → IsLim (app δ n)
  inc : ∀ n, n ∈ (omega : A) → app δ n ⊆ app δ (succ n)
  omega_mem_l : omega ∈ l
  sup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : A) ∧ ξ ∈ app δ n
  mem_tr : ∀ {w z}, z ∈ tr w ↔ z ∈ w ∧ z ∈ X
  ctbl_tr : ∀ w, tr w ≼ᶜ omega
  tr_mem : ∀ w, w ∈ X → w ∈ Vs l → tr w ∈ Y
  rep : ∀ z, z ∈ Y → ∃ F w, F ∈ X ∧ w ∈ X ∧ w ∈ Vs l ∧ z = app F (tr w)
  capture : ∀ n, n ∈ (omega : A) → ∀ D, D ∈ X → Predense (condQ (app δ n)) D → ∃ a, a ∈ D ∧ a ∈ X ∧ tr (sUnion a) ∈ a

namespace HullPair

variable {A V : Type u} [L.Structure A] [L.Structure V] [IsZF A] [IsZF V] {i : EndEmb A V} {δ l : A} (P : HullPair i δ l)

/-! ### The collapses -/

theorem isExt_x : IsExt P.x := fun a b ha hb h => by
  obtain ⟨a, rfl⟩ := P.of_mem_x a ha
  obtain ⟨b, rfl⟩ := P.of_mem_x b hb
  exact congrArg i (Sub.ext (P.mem_x.1 ha) (P.mem_x.1 hb) fun z hz => by simpa using h (i z) (P.mem_x.2 hz))

theorem isExt_y : IsExt P.y := fun a b ha hb h => by
  obtain ⟨a, rfl⟩ := P.of_mem_y a ha
  obtain ⟨b, rfl⟩ := P.of_mem_y b hb
  exact congrArg i (Sub.ext (P.mem_y.1 ha) (P.mem_y.1 hb) fun z hz => by simpa using h (i z) (P.mem_y.2 hz))

/-- The collapse of `X`. -/
noncomputable def cX : EndEmb P.X V := i.colEmb P.X.toSubstructure P.x (fun _ => P.mem_x) P.of_mem_x P.isExt_x

/-- The collapse of `Y`. -/
noncomputable def cY : EndEmb P.Y V := i.colEmb P.Y.toSubstructure P.y (fun _ => P.mem_y) P.of_mem_y P.isExt_y

theorem cX_apply (z : P.X) : P.cX z = col P.x (i z) := rfl

theorem cY_apply (z : P.Y) : P.cY z = col P.y (i z) := rfl

/-- The inclusion of `X` in `Y`, as an elementary embedding. -/
def j : P.X ↪ₑ[L] P.Y where
  toFun z := ⟨z, P.le z.2⟩
  map_formula' n φ c := by
    rw [← P.X.subtype.map_formula φ c, ← P.Y.subtype.map_formula φ]
    exact Iff.rfl

@[simp] theorem coe_j (z : P.X) : (P.j z : A) = z := rfl

/-! ### Traces -/

section Traces

/-- The trace of `X` on a set contains the finite sets of its elements. -/
theorem fins_mem {w s : A} (hs : s ∈ fins (P.tr w)) : s ∈ P.X := by
  refine (P.mem_tr.1 (fins_induction (P := fun s => s ∈ P.tr (fins w)) (P.mem_tr.2 ⟨empty_mem_fins w, Sub.empty_mem⟩) (fun s z _ hz ih => ?_) hs)).2
  obtain ⟨h1, h2⟩ := P.mem_tr.1 ih
  obtain ⟨h3, h4⟩ := P.mem_tr.1 hz
  exact P.mem_tr.2 ⟨insert_mem_fins h1 h3, Sub.union_mem h2 (UT.mem_sub (f := fun _ c => upair (c 0) (c 0)) (by prove_up) P.X ![z] (by simpa using h4))⟩

theorem omega_sub {k : A} (hk : k ∈ (omega : A)) : k ∈ P.X :=
  (P.mem_tr.1 (omega_induction (P := fun k => k ∈ P.tr omega) (by prove_def) (P.mem_tr.2 ⟨empty_mem_omega, Sub.empty_mem⟩)
    (fun _ hk h => P.mem_tr.2 ⟨succ_mem_omega hk, Sub.succ_mem (P.mem_tr.1 h).2⟩) hk)).2

/-- The countable elements of `X` are subsets of `X`. -/
theorem sub_of_ctbl {a b : A} (ha : a ∈ P.X) (h : a ≼ᶜ omega) (hb : b ∈ a) : b ∈ P.X :=
  Sub.subset_of_leC Sub.omega_mem (fun _ => P.omega_sub) ha h b hb

/-- The countable elements of `Y` are subsets of `Y`. -/
theorem sub_of_ctbl' {a b : A} (ha : a ∈ P.Y) (h : a ≼ᶜ omega) (hb : b ∈ a) : b ∈ P.Y :=
  Sub.subset_of_leC Sub.omega_mem (fun _ hk => P.le (P.omega_sub hk)) ha h b hb

/-- A set of `X` that contains the trace of `X` on its union is stationary. -/
theorem isStat_of_tr {a : A} (ha : a ∈ P.X) (h : P.tr (sUnion a) ∈ a) : IsStat a := by
  have hU := Sub.sUnion_mem ha
  by_contra hcon
  have h1 : ∃ F : P.X, IsFunc (F : A) (fins (sUnion a)) (fins (sUnion a)) ∧ ∀ v, v ∈ a → ¬ ClosedUnder (F : A) v := by
    have h2 : ∃ F, IsFunc F (fins (sUnion a)) (fins (sUnion a)) ∧ ∀ v, v ∈ a → ¬ ClosedUnder F v := by
      unfold IsStat at hcon; push Not at hcon; exact hcon
    obtain ⟨F, hF⟩ := (UP.map_iff (P := fun _ c => ∃ F, IsFunc F (fins (sUnion (c 0))) (fins (sUnion (c 0))) ∧ ∀ v, v ∈ c 0 → ¬ ClosedUnder F v)
      (by unfold ClosedUnder; prove_up) (Sub.inc P.X) ![⟨a, ha⟩]).1 h2
    exact ⟨F, (UP.map_iff (P := fun _ c => IsFunc (c 1) (fins (sUnion (c 0))) (fins (sUnion (c 0))) ∧ ∀ v, v ∈ c 0 → ¬ ClosedUnder (c 1) v)
      (by unfold ClosedUnder; prove_up) (Sub.inc P.X) ![⟨a, ha⟩, F]).2 hF⟩
  obtain ⟨F, hF, h2⟩ := h1
  refine h2 _ h fun s hs z hz => ?_
  have h3 : s ∈ fins (sUnion a) := fins_mono (fun z hz => (P.mem_tr.1 hz).1) s hs
  have h4 := hF.app_mem h3
  have h5 : app (F : A) s ∈ P.X := Sub.app_mem F.2 (P.fins_mem hs)
  exact P.mem_tr.2 ⟨fins_subset h4 z hz, P.sub_of_ctbl h5 (fins_leC_omega h4) hz⟩

/-- A set of `X` with `X ∩ w ∈ a`, whose elements are subsets of `w ∈ X`, has the union `w`. -/
theorem sUnion_eq {a w : A} (ha : a ∈ P.X) (hw : w ∈ P.X) (haw : ∀ v, v ∈ a → v ⊆ w) (h : P.tr w ∈ a) : sUnion a = w :=
  Sub.ext (Sub.sUnion_mem ha) hw fun z hz => ⟨fun h1 => by
    obtain ⟨v, hv, hzv⟩ := mem_sUnion.1 h1; exact haw v hv z hzv, fun h1 => mem_sUnion.2 ⟨_, h, P.mem_tr.2 ⟨h1, hz⟩⟩⟩

theorem tr_inter {v w : A} (h : v ⊆ w) : P.tr w ∩ v = P.tr v := ext fun z => by
  rw [mem_inter, P.mem_tr, P.mem_tr]; exact ⟨fun h1 => ⟨h1.2, h1.1.2⟩, fun h1 => ⟨⟨h z h1.1, h1.2⟩, h1.1⟩⟩

theorem tr_subset (w : A) : P.tr w ⊆ w := fun _ hz => (P.mem_tr.1 hz).1

end Traces

/-! ### The ordinal `l` -/

section Sup

include P

theorem isOrd_l : IsOrd l := by
  rw [show l = sUnion (repl omega (app δ)) from ext fun ξ => by
    rw [P.sup, mem_sUnion]
    exact ⟨fun ⟨n, hn, h⟩ => ⟨_, (mem_repl).2 ⟨n, hn, rfl⟩, h⟩, fun ⟨y, hy, h⟩ => by
      obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hy; exact ⟨n, hn, h⟩⟩]
  refine isOrd_sUnion fun α hα => ?_
  obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hα
  exact (P.lim n hn).1

theorem app_mem_l (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {n : A} (hn : n ∈ (omega : A)) : app δ n ∈ l :=
  (P.sup _).2 ⟨_, succ_mem_omega hn, hinc n hn⟩

theorem isLim_l : IsLim l := ⟨P.isOrd_l, ⟨_, P.omega_mem_l⟩, fun ξ hξ => by
  obtain ⟨n, hn, h⟩ := (P.sup ξ).1 hξ
  exact (P.sup _).2 ⟨n, hn, (P.lim n hn).2.2 ξ h⟩⟩

theorem exists_mem_Vs {w : A} (hw : w ∈ Vs l) : ∃ n, n ∈ (omega : A) ∧ w ∈ Vs (app δ n) := by
  obtain ⟨n, hn, h⟩ := (P.sup _).1 ((mem_Vs P.isOrd_l).1 hw)
  exact ⟨n, hn, (mem_Vs (P.lim n hn).1).2 h⟩

end Sup

theorem app_mem_X {n : A} (hn : n ∈ (omega : A)) : app δ n ∈ P.X := Sub.app_mem P.δ_mem (P.omega_sub hn)

/-! ### The generic filters -/

/-- The conditions `a ∈ X` of the countable tower at `δ_n` with `X ∩ ⋃a ∈ a`. -/
def InG (n a : A) : Prop := a ∈ P.X ∧ a ∈ condQ (app δ n) ∧ P.tr (sUnion a) ∈ a

variable {P}

theorem InG.of {n a : A} (ha : a ∈ P.X) (h : a ∈ Vs (app δ n)) (hω : ∀ v, v ∈ a → v ≼ᶜ omega) (h' : P.tr (sUnion a) ∈ a) : P.InG n a :=
  ⟨ha, mem_condQ.2 ⟨h, P.isStat_of_tr ha h', hω⟩, h'⟩

theorem InG.up {n a b : A} (ha : P.InG n a) (hb : b ∈ P.X) (hb' : b ∈ condQ (app δ n)) (h : Pr a b) : P.InG n b :=
  ⟨hb, hb', P.tr_inter h.1 ▸ h.2 _ ha.2.2⟩

theorem InG.dir {n a b : A} (hn : n ∈ (omega : A)) (ha : P.InG n a) (hb : P.InG n b) : ∃ c, P.InG n c ∧ Pr c a ∧ Pr c b := by
  obtain ⟨ha, ha', ha2⟩ := ha
  obtain ⟨hb, hb', hb2⟩ := hb
  have hl := P.lim n hn
  let w := sUnion a ∪ sUnion b
  let c := sep (power w) fun v => v ≼ᶜ omega ∧ v ∩ sUnion a ∈ a ∧ v ∩ sUnion b ∈ b
  have hc : ∀ v, v ∈ c ↔ v ⊆ w ∧ v ≼ᶜ omega ∧ v ∩ sUnion a ∈ a ∧ v ∩ sUnion b ∈ b := fun v => by
    rw [show c = sep (power w) _ from rfl, mem_sep, mem_power]
  have hw : w ∈ P.X := Sub.union_mem (Sub.sUnion_mem ha) (Sub.sUnion_mem hb)
  have hcX : c ∈ P.X := UT.mem_sub (f := fun _ c => sep (power (sUnion (c 0) ∪ sUnion (c 1))) fun v => v ≼ᶜ omega ∧ v ∩ sUnion (c 0) ∈ c 0 ∧ v ∩ sUnion (c 1) ∈ c 1)
    (by prove_up) P.X ![a, b] (by intro i; fin_cases i <;> assumption)
  have hsa : sUnion a ⊆ w := fun z hz => mem_union.2 (.inl hz)
  have hsb : sUnion b ⊆ w := fun z hz => mem_union.2 (.inr hz)
  have htr : P.tr w ∈ c := (hc _).2 ⟨P.tr_subset w, P.ctbl_tr w, by rwa [P.tr_inter hsa], by rwa [P.tr_inter hsb]⟩
  have hU : sUnion c = w := P.sUnion_eq hcX hw (fun v hv => ((hc v).1 hv).1) htr
  refine ⟨c, .of hcX ?_ (fun v hv => ((hc v).1 hv).2.1) (by rwa [hU]), ⟨by rwa [hU], fun v hv => ((hc v).1 hv).2.2.1⟩, by rwa [hU], fun v hv => ((hc v).1 hv).2.2.2⟩
  exact isTrans_mem_Vs hl (fun v hv => ((mem_sep).1 hv).1) (power_mem_Vs hl (union_mem_Vs hl (sUnion_mem_Vs hl (mem_condQ.1 ha').1) (sUnion_mem_Vs hl (mem_condQ.1 hb').1)))

variable (P)

/-- The sequence `δ`, as an element of `X`. -/
def δX : P.X := ⟨δ, P.δ_mem⟩

/-- The ordinal `l`, as an element of `X`. -/
def lX : P.X := ⟨l, P.l_mem⟩

@[simp] theorem coe_δX : (P.δX : A) = δ := rfl

@[simp] theorem coe_lX : (P.lX : A) = l := rfl

theorem mem_omega_X {n : P.X} : n ∈ (omega : P.X) ↔ (n : A) ∈ (omega : A) := (UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) (Sub.inc P.X) ![n]).symm

theorem coe_app_δX (n : P.X) : ((app P.δX n : P.X) : A) = app δ n := UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![P.δX, n]

theorem limX {n : P.X} (hn : n ∈ (omega : P.X)) : IsLim (app P.δX n) :=
  (UP.map_iff (P := fun _ c => IsLim (app (c 0) (c 1))) (by prove_up) (Sub.inc P.X) ![P.δX, n]).1 (P.lim n (P.mem_omega_X.1 hn))

theorem mem_condQ_X {n a : P.X} : a ∈ condQ (app P.δX n) ↔ (a : A) ∈ condQ (app δ n) :=
  (UP.map_iff (P := fun _ c => c 2 ∈ condQ (app (c 0) (c 1))) (by prove_up) (Sub.inc P.X) ![P.δX, n, a]).symm

theorem pr_X {a b : P.X} : Pr a b ↔ Pr (a : A) b := (UP.map_iff (P := fun _ c => Pr (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![a, b]).symm

/-- The filter on the countable tower at `δ_n` of `X`. It is generic, because `X` captures its predense sets. -/
def gen {n : P.X} (hn : n ∈ (omega : P.X)) : Generic (towerQ (app P.δX n) (P.limX hn)) where
  carrier := {a | P.InG n a}
  mem_P ha := P.mem_condQ_X.2 ha.2.1
  up {p q} hp h := by
    obtain ⟨-, h1, h2⟩ := le_towerRel.1 h
    exact InG.up hp q.2 (P.mem_condQ_X.1 h1) (P.pr_X.1 h2)
  dir {p q} hp hq := by
    obtain ⟨c, hc, h1, h2⟩ := InG.dir (P.mem_omega_X.1 hn) hp hq
    have hc' := P.mem_condQ_X (n := n) (a := ⟨c, hc.1⟩) |>.2 hc.2.1
    exact ⟨⟨c, hc.1⟩, hc, le_towerRel.2 ⟨hc', P.mem_condQ_X.2 hp.2.1, P.pr_X.2 h1⟩, le_towerRel.2 ⟨hc', P.mem_condQ_X.2 hq.2.1, P.pr_X.2 h2⟩⟩
  meets D hD := by
    have h1 : Predense (condQ (app P.δX n)) (D ∩ condQ (app P.δX n)) := ⟨fun z hz => (mem_inter.1 hz).2, fun a ha => by
      obtain ⟨d, hd, h⟩ := hD a ha
      obtain ⟨h2, -, h3⟩ := le_towerRel.1 h
      exact ⟨d, mem_inter.2 ⟨hd, h2⟩, d, h2, h3, .refl d⟩⟩
    have h2 := (UP.map_iff (P := fun _ c => Predense (condQ (app (c 0) (c 1))) (c 2)) (by prove_up) (Sub.inc P.X) ![P.δX, n, D ∩ condQ (app P.δX n)]).2 h1
    obtain ⟨a, ha, haX, h3⟩ := P.capture n (P.mem_omega_X.1 hn) _ (D ∩ condQ (app P.δX n)).2 h2
    have h4 := mem_inter.1 (Sub.coe_mem (x := ⟨a, haX⟩).1 ha)
    exact ⟨⟨a, haX⟩, h4.1, haX, P.mem_condQ_X.1 h4.2, h3⟩

theorem mem_gen {n : P.X} (hn : n ∈ (omega : P.X)) {a : P.X} : a ∈ P.gen hn ↔ P.InG n a := by rfl

/-! ### The collapses on the hereditarily countable part -/

theorem map_tr (w : A) : i (P.tr w) = P.x ∩ i w := ext fun u => by
  rw [mem_inter]
  constructor
  · intro hu
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 hu
    exact ⟨P.mem_x.2 (P.mem_tr.1 ha).2, i.mem_iff.2 (P.mem_tr.1 ha).1⟩
  · rintro ⟨h, hu⟩
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 hu
    exact i.mem_iff.2 (P.mem_tr.2 ⟨ha, P.mem_x.1 h⟩)

/-- The collapse of `X` does not move the subsets of a countable transitive set of `X`. -/
theorem cX_eq_self {T : A} (hT : T ∈ P.X) (hT' : IsTrans T) (hTω : T ≼ᶜ omega) {z : P.X} (hz : (z : A) ⊆ T) : P.cX z = i z :=
  col_eq_self (i.isTrans_iff.2 hT') (fun u hu => by obtain ⟨a, ha, rfl⟩ := i.mem_map.1 hu; exact P.mem_x.2 (P.sub_of_ctbl hT hTω ha)) (i.subset_iff.2 hz)

/-- The collapse of `Y` does not move the subsets of a countable transitive set of `Y`. -/
theorem cY_eq_self {T : A} (hT : T ∈ P.Y) (hT' : IsTrans T) (hTω : T ≼ᶜ omega) {z : P.Y} (hz : (z : A) ⊆ T) : P.cY z = i z :=
  col_eq_self (i.isTrans_iff.2 hT') (fun u hu => by obtain ⟨a, ha, rfl⟩ := i.mem_map.1 hu; exact P.mem_y.2 (P.sub_of_ctbl' hT hTω ha)) (i.subset_iff.2 hz)

theorem cX_nat {n : P.X} (hn : n ∈ (omega : P.X)) : P.cX n = i n :=
  P.cX_eq_self Sub.omega_mem isOrd_omega.1 (.refl _) (mem_omega_subset (P.mem_omega_X.1 hn))

/-- On the elements of a transitive set `w`, the collapse of `X` is the one of the trace `X ∩ w`. -/
theorem col_tr {w z : A} (hw : IsTrans w) (hz : z ∈ w) (hzX : z ∈ P.X) : col P.x (i z) = i (col (P.tr w) z) := by
  have hw' := i.isTrans_iff.2 hw
  rw [i.map_col, P.map_tr]
  exact col_congr (T := i w) (fun y hy _ z hz _ => hw' y hy z hz) (fun z hz => by rw [mem_inter]; exact ⟨fun h => ⟨h, hz⟩, fun h => h.1⟩)
    (fun y hy _ z hz _ => hw' y hy z hz) (i.mem_iff.2 hz) (P.mem_x.2 hzX)

/-- The collapse of the trace of `X` on `w` belongs to `Y`. -/
theorem col_tr_mem {w z : A} (hw : w ∈ P.X) (hwl : w ∈ Vs l) (hz : z ∈ P.Y) : col (P.tr w) z ∈ P.Y :=
  UT.mem_sub (f := fun _ c => col (c 0) (c 1)) (by prove_up) P.Y ![P.tr w, z] (by
    intro i; fin_cases i
    · exact P.tr_mem w hw hwl
    · exact hz)

theorem isTrans_col {w m : A} (hw : IsTrans w) : IsTrans (col m w) := fun a ha b hb => by
  obtain ⟨y, hy, -, rfl⟩ := mem_col.1 ha
  obtain ⟨z, hz, h, rfl⟩ := mem_col.1 hb
  exact col_mem_col (hw y hy z hz) h

theorem ctbl_col_tr (w : A) : col (P.tr w) w ≼ᶜ omega := by
  have h : w ∩ P.tr w ≼ᶜ omega := (leC_of_subset fun z hz => (mem_inter.1 hz).2).trans (P.ctbl_tr w)
  rw [col_eq]
  exact (repl_leC_of_leC_ord isOrd_omega h).trans h

/-- **(2)** The collapse of an element of `X ∩ V_l` belongs to the collapse of `Y`. -/
theorem cX_eq_cY {w : A} (hw : w ∈ P.X) (hwl : w ∈ Vs l) (hwt : IsTrans w) {z : P.X} (hz : (z : A) ∈ w) :
    P.cX z = P.cY ⟨col (P.tr w) z, P.col_tr_mem hw hwl (P.le z.2)⟩ := by
  rw [P.cX_apply, P.col_tr hwt hz z.2]
  refine (P.cY_eq_self (z := ⟨_, P.col_tr_mem hw hwl (P.le z.2)⟩) (P.col_tr_mem hw hwl (P.le hw)) (isTrans_col hwt) (P.ctbl_col_tr w) ?_).symm
  exact isTrans_col hwt _ (col_mem_col hz (P.mem_tr.2 ⟨hz, z.2⟩))

theorem exists_cX_eq_cY {z : P.X} (hz : (z : A) ∈ Vs l) : ∃ v : P.Y, P.cX z = P.cY v := by
  have hl := P.isLim_l
  have h1 : succ (rk (z : A)) ∈ l := hl.2.2 _ ((mem_Vs hl.1).1 hz)
  exact ⟨_, P.cX_eq_cY (w := Vs (succ (rk (z : A)))) (Sub.Vs_mem (Sub.succ_mem (UT.mem_sub (f := fun _ c => rk (c 0)) (by prove_up) P.X ![(z : A)] (by
    intro i; fin_cases i; exact z.2)))) (Vs_mem_Vs hl h1) (isTrans_Vs (hl.1.mem h1)) (mem_Vs_succ_rk _)⟩

/-- The collapse of `X` does not send an ordinal above its image under the collapse of `Y`. -/
theorem cX_subset_cY (α : P.X) : IsOrd α → P.cX α ⊆ P.cY (P.j α) := by
  have hP : DP fun c : Fin 1 → V => c 0 ∈ P.x → IsOrd (c 0) → col P.x (c 0) ⊆ col P.y (c 0) := by prove_def
  have key := mem_induction (P := fun u => u ∈ P.x → IsOrd u → col P.x u ⊆ col P.y u) hP (fun u ih hu hO z hz => by
    obtain ⟨a, rfl⟩ := P.of_mem_x u hu
    obtain ⟨b, hb, hbx, rfl⟩ := mem_col.1 hz
    have h1 := ih b hb hbx (hO.mem hb)
    obtain ⟨b, rfl⟩ := P.of_mem_x b hbx
    have hbX := P.mem_x.1 hbx
    have hOb : IsOrd b := i.isOrd_iff.1 (hO.mem hb)
    have hOX : IsOrd (⟨b, hbX⟩ : P.X) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc P.X) ![⟨b, hbX⟩]).1 hOb
    have hOY : IsOrd (⟨a, P.le (P.mem_x.1 hu)⟩ : P.Y) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc P.Y) ![⟨a, P.le (P.mem_x.1 hu)⟩]).1 (i.isOrd_iff.1 hO)
    exact (P.cX.isOrd_iff.2 hOX).mem_of_subset_of_mem (P.cY.isOrd_iff.2 hOY) h1 (col_mem_col hb (P.mem_y.2 (P.le hbX))))
  exact fun hα => key (i (α : A)) (P.mem_x.2 α.2) (i.isOrd_iff.2 ((UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) (Sub.inc P.X) ![α]).2 hα))

/-- **(1)** The ordinals of the collapse of `X` belong to the collapse of `Y`. -/
theorem exists_ord_eq {α : P.X} (hα : IsOrd α) : ∃ β : P.Y, IsOrd β ∧ P.cX α = P.cY β := by
  have hY : IsOrd (P.j α) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) P.j ![α]).2 hα
  rcases ((P.cX.isOrd_iff.2 hα).subset_iff (P.cY.isOrd_iff.2 hY)).1 (P.cX_subset_cY α hα) with h | h
  · obtain ⟨β, hβ, h1⟩ := P.cY.mem_map.1 h
    exact ⟨β, hY.mem hβ, h1⟩
  · exact ⟨_, hY, h⟩

/-! ### The sequence of the generic filters -/

/-- The sequence of the images of the generic filters under the collapse. -/
noncomputable def g : V :=
  lam omega fun n => repl (sep (P.x ∩ app (i (lam omega fun n => condQ (app δ n))) n) fun a => P.x ∩ sUnion a ∈ a) (col P.x)

theorem mem_g {n : P.X} (hn : n ∈ (omega : P.X)) {u : V} : u ∈ app P.g (P.cX n) ↔ ∃ a, a ∈ P.gen hn ∧ u = P.cX a := by
  have hn' := P.mem_omega_X.1 hn
  rw [P.cX_nat hn, g, app_lam (by rw [← i.map_omega]; exact i.mem_iff.2 hn'), mem_repl]
  have hs : ∀ u, u ∈ sep (P.x ∩ app (i (lam omega fun n => condQ (app δ n))) (i n)) (fun a => P.x ∩ sUnion a ∈ a) ↔
      (u ∈ P.x ∧ u ∈ i (condQ (app δ n))) ∧ P.x ∩ sUnion u ∈ u := fun u => by rw [mem_sep, mem_inter, ← i.map_app, app_lam hn']
  simp only [hs]
  constructor
  · rintro ⟨a, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    obtain ⟨a, ha, rfl⟩ := i.mem_map.1 h2
    rw [← i.map_sUnion, ← P.map_tr, i.mem_iff] at h3
    exact ⟨⟨a, P.mem_x.1 h1⟩, ⟨P.mem_x.1 h1, ha, h3⟩, rfl⟩
  · rintro ⟨a, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨i a, ⟨⟨P.mem_x.2 a.2, i.mem_iff.2 h2⟩, by rw [← i.map_sUnion, ← P.map_tr, i.mem_iff]; exact h3⟩, rfl⟩

/-- **(3)** If the sequence `δ` is strictly increasing, then the image of the generic filter at `δ_n` belongs to the collapse of `Y`. -/
theorem exists_g_eq (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {n : P.X} (hn : n ∈ (omega : P.X)) : ∃ v : P.Y, app P.g (P.cX n) = P.cY v := by
  have hn' := P.mem_omega_X.1 hn
  have hO := (P.lim n hn').1
  let w := Vs (app δ (n : A))
  have hw : w ∈ P.X := Sub.Vs_mem (P.app_mem_X hn')
  have hwl : w ∈ Vs l := Vs_mem_Vs P.isLim_l (P.app_mem_l hinc hn')
  have hwt : IsTrans w := isTrans_Vs hO
  let H := sep (P.tr w) fun a => a ∈ condQ (app δ (n : A)) ∧ P.tr w ∩ sUnion a ∈ a
  have hH : ∀ a, a ∈ H ↔ P.InG n a := fun a => by
    rw [show H = sep (P.tr w) _ from rfl, mem_sep, P.mem_tr]
    have h1 : a ∈ w → sUnion a ⊆ w := fun ha z hz => by
      obtain ⟨y, hy, hz⟩ := mem_sUnion.1 hz
      exact hwt y (hwt a ha y hy) z hz
    constructor
    · rintro ⟨⟨h2, h3⟩, h4, h5⟩
      exact ⟨h3, h4, by rwa [P.tr_inter (h1 h2)] at h5⟩
    · rintro ⟨h2, h3, h4⟩
      have h5 := (mem_condQ.1 h3).1
      exact ⟨⟨h5, h2⟩, h3, by rwa [P.tr_inter (h1 h5)]⟩
  let v := repl H (col (P.tr w))
  have hv : v ∈ P.Y := UT.mem_sub (f := fun _ c => repl (sep (c 0) fun a => a ∈ condQ (c 1) ∧ c 0 ∩ sUnion a ∈ a) (col (c 0))) (by prove_up) P.Y
    ![P.tr w, app δ (n : A)] (by
      intro k; fin_cases k
      · exact P.tr_mem w hw hwl
      · exact P.le (P.app_mem_X hn'))
  refine ⟨⟨v, hv⟩, ?_⟩
  rw [P.cY_eq_self (z := ⟨v, hv⟩) (P.col_tr_mem hw hwl (P.le hw)) (isTrans_col hwt) (P.ctbl_col_tr w) fun z hz => by
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hz
    have h1 := P.mem_tr.1 ((mem_sep).1 ha).1
    exact col_mem_col h1.1 (P.mem_tr.2 h1)]
  refine ext fun u => ?_
  rw [P.mem_g hn, i.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, (mem_repl).2 ⟨a, (hH _).2 ha, rfl⟩, by rw [P.cX_apply, P.col_tr hwt (mem_condQ.1 ha.2.1).1 a.2]⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha, rfl⟩ := (mem_repl).1 hb
    have ha' := (hH a).1 ha
    exact ⟨⟨a, ha'.1⟩, ha', by rw [P.cX_apply, P.col_tr hwt (mem_condQ.1 ha'.2.1).1 ha'.1]⟩

theorem cX_mem_g {n : P.X} (hn : n ∈ (omega : P.X)) (a : P.X) : P.cX a ∈ app P.g (P.cX n) ↔ a ∈ P.gen hn := by
  rw [P.mem_g hn]
  exact ⟨fun ⟨b, hb, h⟩ => P.cX.inj h ▸ hb, fun h => ⟨a, h, rfl⟩⟩

/-- Each generic filter is a part of the next one. -/
theorem inG_succ {n a : A} (hn : n ∈ (omega : A)) (ha : a ∈ condQ (app δ n)) : P.InG (succ n) a ↔ P.InG n a := by
  have h : a ∈ condQ (app δ (succ n)) := mem_condQ.2 ⟨Vs_mono (P.lim n hn).1 (P.lim _ (succ_mem_omega hn)).1
    (P.inc n hn) _ (mem_condQ.1 ha).1, (mem_condQ.1 ha).2⟩
  exact ⟨fun h' => ⟨h'.1, ha, h'.2.2⟩, fun h' => ⟨h'.1, h, h'.2.2⟩⟩

theorem exists_g_eq_ev {n : P.X} (hn : n ∈ (omega : P.X)) : ∃ a, app P.g (P.cX n) = ev (app P.g (succ (P.cX n))) (P.cX a) := by
  refine ⟨genN (condQ (app P.δX n)), ext fun u => ?_⟩
  rw [genN, EndEmb.map_selN, mem_ev_selN, ← EndEmb.map_succ, P.mem_g hn]
  have hn' := P.mem_omega_X.1 hn
  have hs : ((succ n : P.X) : A) = succ (n : A) := UT.map_eq (f := fun _ c => succ (c 0)) (by prove_up) (Sub.inc P.X) ![n]
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨P.cX a, (P.mem_g (succ_mem_omega hn)).2 ⟨a, ?_, rfl⟩, ?_⟩
    · rw [P.mem_gen, hs]; exact (P.inG_succ hn' ha.2.1).2 ha
    · rw [← EndEmb.map_opair, EndEmb.mem_iff, mem_repl]; exact ⟨a, (P.gen hn).mem_P ha, rfl⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, ha, rfl⟩ := (P.mem_g (succ_mem_omega hn)).1 hp
    obtain ⟨b, a', h1, rfl, h2⟩ := P.cX.opair_mem.1 h
    obtain ⟨c, hc, h3⟩ := (mem_repl).1 h1
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h3
    obtain rfl := P.cX.inj h2
    refine ⟨a, ?_, rfl⟩
    rw [P.mem_gen, hs] at ha
    exact (P.inG_succ hn' (P.mem_condQ_X.1 hc)).1 ha

/-! ### The sequences of `Y` -/

/-- A sequence of type `ω` of elements of `X` that belongs to `Y` and is bounded in `V_l` is given, after the collapse of its values, by a name of `X` and one of the generic
filters: for `s = F(X ∩ w)`, the value of `s` at `k` is `z` if and only if the set `a` of the countable `v ⊆ w` with `F(v)(k) = z` has the union `w` and is in the filter. -/
theorem exists_name {s W : A} (hs : s ∈ P.Y) (hW : W ∈ P.X) (hf : IsFunc s omega (P.tr W)) : ∃ n : P.X, n ∈ (omega : P.X) ∧ ∃ a : P.X,
    ∀ u, u ∈ ev (app P.g (P.cX n)) (P.cX a) ↔ ∃ k z : P.X, (k : A) ∈ (omega : A) ∧ (z : A) = app s k ∧ u = opair (P.cX k) (P.cX z) := by
  obtain ⟨F, w, hF, hw, hwl, rfl⟩ := P.rep s hs
  obtain ⟨n, hn, hwn⟩ := P.exists_mem_Vs hwl
  let E : A → A → A := fun k z => sep (power w) fun v => v ≼ᶜ omega ∧ app (app F v) k = z
  have hE : ∀ k z v, v ∈ E k z ↔ v ⊆ w ∧ v ≼ᶜ omega ∧ app (app F v) k = z := fun k z v => by
    rw [show E k z = sep (power w) _ from rfl, mem_sep, mem_power]
  let T : A := sep (prod (prod omega W) (condQ (app δ n))) fun q =>
    psnd q = (sep (power w) fun v => v ≼ᶜ omega ∧ app (app F v) (pfst (pfst q)) = psnd (pfst q)) ∧ sUnion (psnd q) = w
  have hT : ∀ k z a, opair (opair k z) a ∈ T ↔ ((k ∈ (omega : A) ∧ z ∈ W) ∧ a ∈ condQ (app δ n)) ∧ a = E k z ∧ sUnion a = w := fun k z a => by
    rw [show T = sep _ _ from rfl, mem_sep, opair_mem_prod, opair_mem_prod]
    simp only [pfst_opair, psnd_opair]; rfl
  have hTs : T ⊆ prod (prod omega W) (condQ (app δ n)) := fun q hq => by
    rw [show T = sep _ _ from rfl, mem_sep] at hq; exact hq.1
  have hTX : T ∈ P.X := UT.mem_sub (f := fun _ c => sep (prod (prod omega (c 0)) (condQ (app (c 1) (c 2)))) fun q =>
    psnd q = (sep (power (c 3)) fun v => v ≼ᶜ omega ∧ app (app (c 4) v) (pfst (pfst q)) = psnd (pfst q)) ∧ sUnion (psnd q) = c 3) (by prove_up) P.X
      ![W, δ, n, w, F] (by
        intro k; fin_cases k
        · exact hW
        · exact P.δ_mem
        · exact P.omega_sub hn
        · exact hw
        · exact hF)
  have hn' : (⟨n, P.omega_sub hn⟩ : P.X) ∈ (omega : P.X) := P.mem_omega_X.2 hn
  refine ⟨⟨n, P.omega_sub hn⟩, hn', selN ⟨T, hTX⟩, fun u => ?_⟩
  rw [EndEmb.map_selN, mem_ev_selN]
  have hop : ∀ a b : P.X, ((opair a b : P.X) : A) = opair (a : A) b := fun a b =>
    UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![a, b]
  constructor
  · rintro ⟨p, hp, h⟩
    obtain ⟨a, ha, rfl⟩ := (P.mem_g hn').1 hp
    obtain ⟨q, a', h1, rfl, h2⟩ := P.cX.opair_mem.1 h
    obtain rfl := P.cX.inj h2
    rw [← Sub.coe_mem, hop] at h1
    obtain ⟨k, z, -, -, hq⟩ := mem_prod.1 (opair_mem_prod.1 (hTs _ h1)).1
    rw [hq, hT] at h1
    obtain ⟨⟨⟨hk, hz⟩, -⟩, h3, h4⟩ := h1
    have h5 := ha.2.2
    rw [h4, h3, hE] at h5
    have hzX : z ∈ P.X := by rw [← h5.2.2]; exact (P.mem_tr.1 (hf.app_mem hk)).2
    refine ⟨⟨k, P.omega_sub hk⟩, ⟨z, hzX⟩, hk, h5.2.2.symm, ?_⟩
    rw [← EndEmb.map_opair]
    exact congrArg _ (Subtype.ext (by rw [hq, hop]))
  · rintro ⟨k, z, hk, hz, rfl⟩
    have h1 : E k z ∈ P.X := UT.mem_sub (f := fun _ c => sep (power (c 0)) fun v => v ≼ᶜ omega ∧ app (app (c 1) v) (c 2) = c 3) (by prove_up) P.X
      ![w, F, k, z] (by
        intro k; fin_cases k
        · exact hw
        · exact hF
        · exact Subtype.property _
        · exact Subtype.property _)
    have h2 : P.tr w ∈ E k z := (hE _ _ _).2 ⟨P.tr_subset w, P.ctbl_tr w, hz.symm⟩
    have h3 := P.sUnion_eq h1 hw (fun v hv => ((hE _ _ v).1 hv).1) h2
    have hl := P.lim n hn
    have h4 : P.InG n (E k z) := .of h1 (isTrans_mem_Vs hl (fun v hv => mem_power.2 ((hE _ _ v).1 hv).1) (power_mem_Vs hl hwn)) (fun v hv => ((hE _ _ v).1 hv).2.1)
      (by rwa [h3])
    refine ⟨P.cX ⟨_, h1⟩, (P.mem_g hn').2 ⟨_, h4, rfl⟩, ?_⟩
    rw [← EndEmb.map_opair, ← EndEmb.map_opair, EndEmb.mem_iff, ← Sub.coe_mem, hop, hop, hT]
    exact ⟨⟨⟨hk, by rw [hz]; exact (P.mem_tr.1 (hf.app_mem hk)).1⟩, h4.2.1⟩, rfl, h3⟩

/-! ### The reals of `Y` -/

theorem cY_nat {n : P.Y} (hn : (n : A) ∈ (omega : A)) : P.cY n = i n :=
  P.cY_eq_self Sub.omega_mem isOrd_omega.1 (.refl _) (mem_omega_subset hn)

theorem mem_omega_Y {n : P.Y} : n ∈ (omega : P.Y) ↔ (n : A) ∈ (omega : A) := (UP.map_iff (P := fun _ c => c 0 ∈ omega) (by prove_up) (Sub.inc P.Y) ![n]).symm

theorem mem_Rl_Y {r : P.Y} : r ∈ Rl P.Y ↔ (r : A) ∈ Rl A := (UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) (Sub.inc P.Y) ![r]).symm

theorem cY_mem_Rl {r : P.Y} : P.cY r ∈ Rl V ↔ r ∈ Rl P.Y := by rw [mem_Rl, mem_Rl, ← P.cY.map_omega, P.cY.isFunc_iff]

theorem cX_mem_Rl {r : P.X} : P.cX r ∈ Rl V ↔ r ∈ Rl P.X := by rw [mem_Rl, mem_Rl, ← P.cX.map_omega, P.cX.isFunc_iff]

/-- A real of the collapse of `Y` belongs to the extension of the collapse of `X` by one of the generic filters. -/
theorem exists_real_eq_ev {r : P.Y} (hr : r ∈ Rl P.Y) : ∃ n : P.X, n ∈ (omega : P.X) ∧ ∃ a : P.X, P.cY r = ev (app P.g (P.cX n)) (P.cX a) := by
  have hrA := mem_Rl.1 (P.mem_Rl_Y.1 hr)
  have hω : P.tr omega = omega := ext fun z => by rw [P.mem_tr]; exact ⟨fun h => h.1, fun h => ⟨h, P.omega_sub h⟩⟩
  obtain ⟨n, hn, a, ha⟩ := P.exists_name r.2 Sub.omega_mem (by rwa [hω])
  refine ⟨n, hn, a, ext fun u => ?_⟩
  have hrV := mem_Rl.1 (P.cY_mem_Rl.2 hr)
  have happ : ∀ k : P.Y, ((app r k : P.Y) : A) = app (r : A) k := fun k => UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (Sub.inc P.Y) ![r, k]
  rw [ha, hrV.mem_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [← P.cY.map_omega] at hk
    obtain ⟨k, hk, rfl⟩ := P.cY.mem_map.1 hk
    have hk' := P.mem_omega_Y.1 (P.cY.mem_iff.1 hk)
    have h1 := hrA.app_mem hk'
    have hkX : (⟨k, P.omega_sub hk'⟩ : P.X) ∈ (omega : P.X) := P.mem_omega_X.2 hk'
    have hzX : (⟨app (r : A) k, P.omega_sub h1⟩ : P.X) ∈ (omega : P.X) := P.mem_omega_X.2 h1
    refine ⟨⟨k, P.omega_sub hk'⟩, ⟨app (r : A) k, P.omega_sub h1⟩, hk', rfl, ?_⟩
    rw [P.cX_nat hkX, P.cX_nat hzX, ← P.cY.map_app, P.cY_nat hk', P.cY_nat (by rw [happ]; exact h1), happ]
  · rintro ⟨k, z, hk, hz, rfl⟩
    have h1 := hrA.app_mem hk
    rw [← hz] at h1
    refine ⟨P.cX k, by rw [← P.cX.map_omega]; exact P.cX.mem_iff.2 (P.mem_omega_X.2 hk), ?_⟩
    let k' : P.Y := ⟨k, P.le k.2⟩
    have h2 : ((app r k' : P.Y) : A) = z := (happ k').trans hz.symm
    have h3 : P.cX k = P.cY k' := (P.cX_nat (P.mem_omega_X.2 hk)).trans (P.cY_nat (n := k') hk).symm
    have h4 : P.cX z = P.cY (app r k') := by rw [P.cX_nat (P.mem_omega_X.2 h1), P.cY_nat (h2.symm ▸ h1), h2]
    rw [h4, h3, P.cY.map_app]

/-- If the sequence `δ` is strictly increasing, then a real of the extension of the collapse of `X` by one of the generic filters belongs to the collapse of `Y`. -/
theorem exists_real_eq_cY (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {y : V} (hy : y ∈ Rl V) {n : P.X} (hn : n ∈ (omega : P.X)) {a : P.X} (h : y = ev (app P.g (P.cX n)) (P.cX a)) :
    ∃ r : P.Y, y = P.cY r := by
  let G := P.gen hn
  let e : EndEmb G.Ext V := Generic.evEmb P.cX (P.cX_mem_g hn)
  obtain ⟨Q, hQ, h1⟩ := G.exists_decides_mem (G.val a)
  let T : P.X := sep (prod (condQ (app P.δX n)) (prod omega omega)) fun q => Q (pfst q) (psnd q)
  have hQ' : ∀ {m : ℕ} {f g : (Fin m → P.X) → P.X}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ hf hg
  have hT : ∀ p z, opair p z ∈ T ↔ (p ∈ condQ (app P.δX n) ∧ z ∈ prod omega omega) ∧ Q p z := fun p z => by
    rw [show T = sep _ _ from rfl, mem_sep, opair_mem_prod, pfst_opair, psnd_opair]
  have hn' := P.mem_omega_X.1 hn
  have hTl : (T : A) ∈ Vs l := by
    have hl := P.isLim_l
    have hωl := P.omega_mem_l
    have h2 : (prod (condQ (app δ (n : A))) (prod omega omega) : A) ∈ Vs l := prod_mem_Vs hl
      (isTrans_mem_Vs hl (fun a ha => (mem_condQ.1 ha).1) (Vs_mem_Vs hl (P.app_mem_l hinc hn'))) (prod_mem_Vs hl (ord_mem_Vs hl hωl) (ord_mem_Vs hl hωl))
    refine isTrans_mem_Vs hl ?_ h2
    have h3 : T ⊆ prod (condQ (app P.δX n)) (prod omega omega) := fun q hq => by rw [show T = sep _ _ from rfl, mem_sep] at hq; exact hq.1
    exact (UP.map_iff (P := fun _ c => c 0 ⊆ prod (condQ (app (c 1) (c 2))) (prod omega omega)) (by prove_up) (Sub.inc P.X) ![T, P.δX, n]).2 h3
  obtain ⟨v, hv⟩ := P.exists_cX_eq_cY hTl
  obtain ⟨g', hg'⟩ := P.exists_g_eq hinc hn
  refine ⟨NameSpace.rdn v g', ?_⟩
  rw [EndEmb.map_rdn, ← hv, ← hg']
  refine ext fun u => ?_
  have hyf := mem_Rl.1 hy
  have key : ∀ k m : P.X, opair (P.cX k) (P.cX m) ∈ y ↔ ∃ p, p ∈ G ∧ Q p (opair k m) := fun k m => by
    have h2 := e.mem_iff (x := G.chkEmb (opair k m)) (y := G.val a)
    rw [h1, ← h2, h, G.chkEmb_apply, Generic.evEmb_chk, Generic.evEmb_val, P.cX.map_opair]
  constructor
  · intro hu
    obtain ⟨k, m, hk, hm, rfl⟩ := mem_prod.1 (hyf.1 u hu)
    refine NameSpace.opair_mem_rdn.2 ⟨⟨hk, hm⟩, ?_⟩
    rw [← P.cX.map_omega] at hk hm
    obtain ⟨k, hk, rfl⟩ := P.cX.mem_map.1 hk
    obtain ⟨m, hm, rfl⟩ := P.cX.mem_map.1 hm
    obtain ⟨p, hp, h2⟩ := (key k m).1 hu
    refine ⟨P.cX p, (P.mem_g hn).2 ⟨p, hp, rfl⟩, ?_⟩
    rw [← EndEmb.map_opair, ← EndEmb.map_opair, EndEmb.mem_iff, hT]
    exact ⟨⟨G.mem_P hp, opair_mem_prod.2 ⟨P.cX.mem_iff.1 hk, P.cX.mem_iff.1 hm⟩⟩, h2⟩
  · intro hu
    rw [NameSpace.rdn, mem_sep] at hu
    obtain ⟨hu, q, hq, h2⟩ := hu
    obtain ⟨p, hp, rfl⟩ := (P.mem_g hn).1 hq
    obtain ⟨p', z, h3, h4, rfl⟩ := P.cX.opair_mem.1 h2
    obtain rfl := P.cX.inj h4
    obtain ⟨⟨-, h5⟩, h6⟩ := (hT _ _).1 h3
    obtain ⟨k, m, -, -, rfl⟩ := mem_prod.1 h5
    rw [P.cX.map_opair]
    exact (key k m).2 ⟨p, hp, h6⟩

theorem exists_nat {n : V} (hn : n ∈ (omega : V)) : ∃ m : P.X, m ∈ (omega : P.X) ∧ n = P.cX m := by
  rw [← P.cX.map_omega] at hn; exact P.cX.mem_map.1 hn

/-- **(4)** If the sequence `δ` is strictly increasing, then the reals of the collapse of `Y` are the reals of the extensions of the collapse of `X` by the generic filters. -/
theorem real_iff (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {y : V} (hy : y ∈ Rl V) : (∃ n a, n ∈ (omega : V) ∧ y = ev (app P.g n) (P.cX a)) ↔ ∃ r : P.Y, y = P.cY r := by
  constructor
  · rintro ⟨n, a, hn, h⟩
    obtain ⟨n, hn', rfl⟩ := P.exists_nat hn
    exact P.exists_real_eq_cY hinc hy hn' h
  · rintro ⟨r, rfl⟩
    obtain ⟨n, hn, a, h⟩ := P.exists_real_eq_ev (P.cY_mem_Rl.1 hy)
    exact ⟨P.cX n, a, by rw [← P.cX.map_omega]; exact P.cX.mem_iff.2 hn, h⟩

theorem isLim_lX : IsLim P.lX := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc P.X) ![P.lX]).1 P.isLim_l

theorem app_mem_lX (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {n : P.X} (hn : n ∈ (omega : P.X)) : app P.δX n ∈ P.lX := by
  rw [← Sub.coe_mem, P.coe_app_δX]; exact P.app_mem_l hinc (P.mem_omega_X.1 hn)

theorem towerQ_mem (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) {n : P.X} (hn : n ∈ (omega : P.X)) :
    (towerQ (app P.δX n) (P.limX hn)).P ∈ Vs P.lX ∧ (towerQ (app P.δX n) (P.limX hn)).R ∈ Vs P.lX := by
  have hl := P.isLim_lX
  have h1 : condQ (app P.δX n) ∈ Vs P.lX := isTrans_mem_Vs hl (fun a ha => (mem_condQ.1 ha).1) (Vs_mem_Vs hl (P.app_mem_lX hinc hn))
  refine ⟨h1, isTrans_mem_Vs hl (fun z hz => ?_) (prod_mem_Vs hl h1 h1)⟩
  change z ∈ towerRel _ at hz
  rw [towerRel, mem_sep] at hz
  exact hz.1

/-- **(5)** If the sequence `δ` is strictly increasing, then the generic filters form a chain below the image of `l`. -/
theorem isChain (hinc : ∀ n, n ∈ (omega : A) → app δ n ∈ app δ (succ n)) : IsChain P.cX P.lX P.g where
  small n hn := by
    obtain ⟨n, hn', rfl⟩ := P.exists_nat hn
    exact ⟨towerQ (app P.δX n) (P.limX hn'), (P.towerQ_mem hinc hn').1, (P.towerQ_mem hinc hn').2, P.gen hn', fun x => P.mem_g hn'⟩
  mono n hn := by
    obtain ⟨n, hn', rfl⟩ := P.exists_nat hn
    exact P.exists_g_eq_ev hn'
  ctbl η hη := by
    have hηl : (η : A) ∈ l := Sub.coe_mem.2 hη
    have hVX : ((Vs η : P.X) : A) = Vs (η : A) := UT.map_eq (f := fun _ c => Vs (c 0)) (by prove_up) (Sub.inc P.X) ![η]
    by_cases hne : ∃ z, z ∈ P.tr (Vs (η : A))
    · have hVl : Vs (η : A) ∈ Vs l := Vs_mem_Vs P.isLim_l hηl
      let S : P.Y := ⟨P.tr (Vs (η : A)), P.tr_mem _ (Sub.Vs_mem η.2) hVl⟩
      obtain ⟨s, hs⟩ := (UP.map_iff (P := fun _ c => ∃ f, IsEnumOf f (c 0)) (by prove_up) (Sub.inc P.Y) ![S]).1 (exists_isEnumOf (P.ctbl_tr _) hne)
      obtain ⟨hs1, hs2⟩ : IsEnumOf (s : A) (P.tr (Vs (η : A))) := (UP.map_iff (P := fun _ c => IsEnumOf (c 1) (c 0)) (by prove_up) (Sub.inc P.Y) ![S, s]).2 hs
      obtain ⟨n, hn, a, ha⟩ := P.exists_name s.2 (Sub.Vs_mem η.2) hs1
      refine ⟨P.cX n, by rw [← P.cX.map_omega]; exact P.cX.mem_iff.2 hn, a, fun x hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := P.cX.mem_map.1 hx
      obtain ⟨k, hk, h1⟩ := hs2 z (P.mem_tr.2 ⟨hVX ▸ Sub.coe_mem.2 hz, z.2⟩)
      have hkX : (⟨k, P.omega_sub hk⟩ : P.X) ∈ (omega : P.X) := P.mem_omega_X.2 hk
      refine ⟨P.cX ⟨k, P.omega_sub hk⟩, by rw [← P.cX.map_omega]; exact P.cX.mem_iff.2 hkX, ?_⟩
      refine app_eq_of (( ha _).2 ⟨⟨k, P.omega_sub hk⟩, z, hk, h1.symm, rfl⟩) fun b hb => ?_
      obtain ⟨k', z', -, h2, h3⟩ := (ha _).1 hb
      obtain ⟨h4, rfl⟩ := opair_inj.1 h3
      obtain rfl := P.cX.inj h4
      exact congrArg _ (Subtype.ext (h2.trans h1))
    · refine ⟨∅, empty_mem_omega, ∅, fun x hx => ?_⟩
      obtain ⟨z, hz, rfl⟩ := P.cX.mem_map.1 hx
      exact (hne ⟨z, P.mem_tr.2 ⟨hVX ▸ Sub.coe_mem.2 hz, z.2⟩⟩).elim

/-! ### Trees -/

theorem cY_j_nat {n : P.X} (hn : n ∈ (omega : P.X)) : P.cY (P.j n) = P.cX n := by
  rw [P.cX_nat hn, P.cY_nat (n := P.j n) (P.mem_omega_X.1 hn), P.coe_j]

/-- **(2)** The inclusion does not move the reals. -/
theorem cY_j_real {r : P.X} (hr : r ∈ Rl P.X) : P.cY (P.j r) = P.cX r := by
  have hr' : P.j r ∈ Rl P.Y := (UP.map_iff (P := fun A c => c 0 ∈ Rl A) (by prove_up) P.j ![r]).2 hr
  have h1 := mem_Rl.1 (P.cX_mem_Rl.2 hr)
  refine (mem_Rl.1 (P.cY_mem_Rl.2 hr')).ext h1 fun k hk => ?_
  obtain ⟨k, hk', rfl⟩ := P.exists_nat hk
  rw [← P.cX.map_app, ← P.cY_j_nat hk', ← P.cY_j_nat ((mem_Rl.1 hr).app_mem hk'), ← P.cY.map_app]
  exact congrArg _ (UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) P.j ![r, k]).symm

/-- **(6)** The projection of a tree of `X`, after the collapse of `X`, is contained in the projection of the same tree after the collapse of `Y`. -/
theorem proj_subset {S α : P.X} (hS : IsTreeOn S α) : proj (P.cX S) (P.cX α) ⊆ proj (P.cY (P.j S)) (P.cY (P.j α)) := fun r hr => by
  obtain ⟨hr, b, hb, h⟩ := mem_proj.1 hr
  -- the map from one collapse to the other
  let ι : V := repl (P.x ∩ i (α : A)) fun ξ => opair (col P.x ξ) (col P.y ξ)
  have hι : ∀ ξ : P.X, ξ ∈ α → app ι (P.cX ξ) = P.cY (P.j ξ) := fun ξ hξ => by
    refine app_eq_of ((mem_repl).2 ⟨i (ξ : A), mem_inter.2 ⟨P.mem_x.2 ξ.2, i.mem_iff.2 (Sub.coe_mem.2 hξ)⟩, rfl⟩) fun c hc => ?_
    obtain ⟨u, hu, h1⟩ := (mem_repl).1 hc
    obtain ⟨h2, h3⟩ := mem_inter.1 hu
    obtain ⟨a, rfl⟩ := P.of_mem_x u h2
    obtain ⟨h4, rfl⟩ := opair_inj.1 h1
    have h5 : ξ = ⟨a, P.mem_x.1 h2⟩ := P.cX.inj h4
    subst h5; rfl
  let b' : V := lam omega fun k => app ι (app b k)
  have hb' : IsFunc b' omega (P.cY (P.j α)) := (isFn_lam _).isFunc fun k hk => by
    rw [app_lam hk]
    obtain ⟨ξ, hξ, h1⟩ := P.cX.mem_map.1 (hb.app_mem hk)
    rw [h1, hι ξ hξ, P.cY.mem_iff]
    exact (UP.map_iff (P := fun _ c => c 0 ∈ c 1) (by prove_up) P.j ![ξ, α]).2 hξ
  refine mem_proj.2 ⟨hr, b', hb', fun n hn => ?_⟩
  obtain ⟨p, hp, h1⟩ := P.cX.mem_map.1 (h n hn)
  obtain ⟨s, t, rfl, h2, h3⟩ := P.cX.opair_eq h1.symm
  obtain ⟨m, hm, hs, ht⟩ := hS.exists_of_mem hp
  have hnω := mem_omega_subset hn
  have hnm : n = P.cX m := by rw [← (hr.rst hnω).dom_eq, h2, ← P.cX.map_dom, hs.dom_eq]
  have hj : ∀ {f k : P.X}, P.j (app f k) = app (P.j f) (P.j k) := fun {f k} => UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) P.j ![f, k]
  have hfs : IsFunc (P.cY (P.j s)) n omega := by
    rw [hnm, ← P.cY_j_nat hm, ← P.cY.map_omega, P.cY.isFunc_iff]
    exact (UP.map_iff (P := fun _ c => IsFunc (c 0) (c 1) omega) (by prove_up) P.j ![s, m]).2 hs
  have hft : IsFunc (P.cY (P.j t)) n (P.cY (P.j α)) := by
    rw [hnm, ← P.cY_j_nat hm, P.cY.isFunc_iff]
    exact (UP.map_iff (P := fun _ c => IsFunc (c 0) (c 1) (c 2)) (by prove_up) P.j ![t, m, α]).2 ht
  have hk : ∀ k, k ∈ n → ∃ k' : P.X, k' ∈ m ∧ k = P.cX k' ∧ k = P.cY (P.j k') := fun k hk => by
    rw [hnm] at hk
    obtain ⟨k, hk', rfl⟩ := P.cX.mem_map.1 hk
    exact ⟨k, hk', rfl, (P.cY_j_nat (mem_omega_subset hm k hk')).symm⟩
  have e1 : rst r n = P.cY (P.j s) := (hr.rst hnω).ext hfs fun k hkn => by
    obtain ⟨k', hk', h4, h5⟩ := hk k hkn
    rw [h2, h4, ← P.cX.map_app, ← P.cY_j_nat (hs.app_mem hk'), ← h4, h5, ← P.cY.map_app, hj]
  have e2 : rst b' n = P.cY (P.j t) := (hb'.rst hnω).ext hft fun k hkn => by
    obtain ⟨k', hk', h4, h5⟩ := hk k hkn
    rw [hb'.app_rst hnω hkn, app_lam (hnω k hkn), ← hb.app_rst hnω hkn, h3, h4, ← P.cX.map_app, hι _ (ht.app_mem hk'), ← h4, h5, ← P.cY.map_app, hj]
  rw [e1, e2, ← P.cY.map_opair, P.cY.mem_iff]
  exact (UP.map_iff (P := fun _ c => opair (c 0) (c 1) ∈ c 2) (by prove_up) P.j ![s, t, S]).2 hp

theorem isTreeOn_j {S α : P.X} (hS : IsTreeOn S α) : IsTreeOn (P.j S) (P.j α) := (UP.map_iff (P := fun _ c => IsTreeOn (c 0) (c 1)) (by prove_up) P.j ![S, α]).2 hS

theorem isOrd_j {α : P.X} (hα : IsOrd α) : IsOrd (P.j α) := (UP.map_iff (P := fun _ c => IsOrd (c 0)) (by prove_up) P.j ![α]).2 hα

theorem j_proj (S α : P.X) : P.j (proj S α) = proj (P.j S) (P.j α) := UT.map_eq (f := fun _ c => proj (c 0) (c 1)) (by prove_up) P.j ![S, α]

/-- **(7)** If `S₀` and `S₁` are trees of `X` that complement each other for the countable towers at the `δ_n`, with the set of reals `B`, then the reals of `Y` in the image of `B` are the ones in the
projection of the collapse of `S₀`. -/
theorem mem_j_iff {B S₀ S₁ α : P.X} (h : ∀ (n : P.X) (hn : n ∈ (omega : P.X)), IsCompl (towerQ (app P.δX n) (P.limX hn)) B S₀ S₁ α) {r : P.Y} (hr : r ∈ Rl P.Y) :
    r ∈ P.j B ↔ P.cY r ∈ proj (P.cX S₀) (P.cX α) := by
  obtain ⟨n, hn, a, ha⟩ := P.exists_real_eq_ev hr
  have hc := h n hn
  have hα := WellOrderable.of_ord hc.isOrd
  have hα' := WellOrderable.of_ord (P.isOrd_j hc.isOrd)
  let G := P.gen hn
  let e : EndEmb G.Ext V := Generic.evEmb P.cX (P.cX_mem_g hn)
  have he : e (G.val a) = P.cY r := by rw [Generic.evEmb_val, ha]
  have hechk : ∀ z, e (G.chkEmb z) = P.cX z := fun z => Generic.evEmb_chk P.cX (P.cX_mem_g hn) z
  have hreal : G.val a ∈ Rl G.Ext := by
    rw [mem_Rl, ← e.isReal_iff, he]; exact mem_Rl.1 (P.cY_mem_Rl.2 hr)
  have hup : ∀ {S : P.X}, IsTreeOn S α → G.val a ∈ proj (G.chkEmb S) (G.chkEmb α) → P.cY r ∈ proj (P.cX S) (P.cX α) := fun {S} hS h1 => by
    have h2 := (e.mem_proj_iff_of_ord (G.chkEmb.isTreeOn hS) (.of_ord (G.chkEmb.isOrd_iff.2 hc.isOrd))).2 h1
    rwa [he, hechk, hechk] at h2
  have hY : ∀ {S : P.X}, IsTreeOn S α → P.cY r ∈ proj (P.cX S) (P.cX α) → r ∈ P.j (proj S α) := fun {S} hS h1 => by
    rw [P.j_proj, ← P.cY.mem_proj_iff_of_ord (P.isTreeOn_j hS) hα']; exact P.proj_subset hS _ h1
  constructor
  · intro h1
    by_contra hcon
    have h2 : G.val a ∈ proj (G.chkEmb S₁) (G.chkEmb α) := by
      by_contra h3
      exact hcon (hup hc.tree₀ (hc.generic G ▸ mem_sdiff.2 ⟨hreal, h3⟩))
    have h3 := hY hc.tree₁ (hup hc.tree₁ h2)
    rw [hc.proj₁] at h3
    have h4 : r ∉ P.j B := by
      have := UT.map_eq (f := fun A c => Rl A \ c 0) (by prove_up) P.j ![B]
      exact (mem_sdiff.1 (this ▸ h3 : r ∈ Rl P.Y \ P.j B)).2
    exact h4 h1
  · intro h1
    have h2 := hY hc.tree₀ h1
    rwa [hc.proj₀] at h2

/-! ### The missed sets -/

/-- **The filter of a descending sequence.** Let `s` be a descending sequence of conditions in the trace `v` of `X` on `V_{ρ+1}` that meets the dense sets of `v`, for a poset `ℙ ∈ V_ρ` of `X`, and
let `s` decide the coherent name `t ∈ X` to be the real `z` of `Y`. Then the elements of `X` above some `s(n)` form a filter that is generic over `X`, and in its extension the name `t` gives
the real `z`. -/
theorem exists_generic_of_seq {ℙ : ForcingNotion P.X} {t ρ : P.X} {s : A} {z : P.Y} (hρ : IsLim (ρ : A)) (hPρ : (ℙ.P : A) ∈ Vs (ρ : A)) (hcoh : NameSpace.Coh (ℙ.P : A) ℙ.R t)
    (hs : IsFunc s omega (P.tr (Vs (succ (ρ : A))))) (hds : ∀ n, n ∈ (omega : A) → Le (ℙ.P : A) ℙ.R (app s (succ n)) (app s n))
    (hmt : ∀ D, D ∈ P.tr (Vs (succ (ρ : A))) → NameSpace.Dns (ℙ.P : A) ℙ.R D → ∃ n, n ∈ (omega : A) ∧ ∃ d, d ∈ D ∧ d ∈ P.tr (Vs (succ (ρ : A))) ∧ Le (ℙ.P : A) ℙ.R (app s n) d)
    (hdc : ∀ n, n ∈ (omega : A) → ∃ m, m ∈ (omega : A) ∧ NameSpace.Dec (ℙ.P : A) ℙ.R t n (app z n) (app s m)) (hzR : IsFunc (z : A) omega omega) :
    ∃ (G : Generic ℙ) (e : EndEmb G.Ext V), (∀ w, e (G.chkEmb w) = P.cX w) ∧ (∀ p : P.X, (p : A) = app s ∅ → p ∈ G) ∧ e (NameSpace.rdn (G.chkEmb t) G.gen) = P.cY z := by
  have hpo : IsPoset (ℙ.P : A) ℙ.R := (UP.map_iff (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![ℙ.P, ℙ.R]).2 ℙ.isPoset
  have hvX : ∀ {a : A}, a ∈ P.tr (Vs (succ (ρ : A))) → a ∈ P.X := fun h => (P.mem_tr.1 h).2
  have hsX : ∀ n, n ∈ (omega : A) → app s n ∈ P.X := fun n hn => hvX (hs.app_mem hn)
  have hle : ∀ {p q : P.X}, Le ℙ.P ℙ.R p q ↔ Le (ℙ.P : A) ℙ.R p q := fun {p q} =>
    (UP.map_iff (P := fun _ c => Le (c 0) (c 1) (c 2) (c 3)) (by prove_up) (Sub.inc P.X) ![ℙ.P, ℙ.R, p, q]).symm
  have hdesc := fun {n m} => le_of_desc (n := n) (m := m) hpo hds
  let G : Generic ℙ := {
    carrier := {q | ∃ n, n ∈ (omega : A) ∧ Le (ℙ.P : A) ℙ.R (app s n) q}
    mem_P := fun {q} ⟨n, _, h⟩ => Sub.coe_mem.1 h.2.1
    up := fun {p q} ⟨n, hn, h⟩ hpq => ⟨n, hn, hpo.trans h (hle.1 hpq)⟩
    dir := fun {p q} ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => by
      obtain ⟨k, hk, h4, h5⟩ : ∃ k, k ∈ (omega : A) ∧ n ⊆ k ∧ m ⊆ k := by
        rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h | h
        · exact ⟨m, hm, (isOrd_of_mem_omega hm).1 n h, Subset.refl _⟩
        · exact ⟨n, hn, Subset.refl _, h⟩
      have h6 := hdesc hn hk h4
      exact ⟨⟨_, hsX k hk⟩, ⟨k, hk, hpo.refl h6.1⟩, hle.2 (hpo.trans h6 h), hle.2 (hpo.trans (hdesc hm hk h5) h')⟩
    meets := fun D hD => by
      have h4 : NameSpace.Dns ℙ.P ℙ.R (D ∩ ℙ.P) := ⟨fun z hz => (mem_inter.1 hz).2, fun p hp => by
        obtain ⟨d, hd, h⟩ := hD p hp; exact ⟨d, mem_inter.2 ⟨hd, h.1⟩, h⟩⟩
      have h5 : ((D ∩ ℙ.P : P.X) : A) ∈ P.tr (Vs (succ (ρ : A))) := by
        have h6 : ((D ∩ ℙ.P : P.X) : A) = (D : A) ∩ ℙ.P := UT.map_eq (f := fun _ c => c 0 ∩ c 1) (by prove_up) (Sub.inc P.X) ![D, ℙ.P]
        refine P.mem_tr.2 ⟨?_, (D ∩ ℙ.P).2⟩
        rw [Vs_succ hρ.1, mem_power, h6]
        exact fun z hz => isTrans_Vs hρ.1 _ hPρ _ (mem_inter.1 hz).2
      obtain ⟨n, hn, d, hd, hdv, h⟩ := hmt _ h5 ((UP.map_iff (P := fun _ c => NameSpace.Dns (c 0) (c 1) (c 2)) (by prove_up) (Sub.inc P.X) ![ℙ.P, ℙ.R, D ∩ ℙ.P]).2 h4)
      exact ⟨⟨d, hvX hdv⟩, (mem_inter.1 (Sub.coe_mem (x := ⟨d, hvX hdv⟩).1 hd)).1, n, hn, h⟩ }
  have hG : ∀ q : P.X, q ∈ G ↔ ∃ n, n ∈ (omega : A) ∧ Le (ℙ.P : A) ℙ.R (app s n) q := fun q => by rfl
  -- the image of the filter
  let gg : V := repl (sep P.x fun u => ∃ n, n ∈ (omega : V) ∧ Le (i (ℙ.P : A)) (i (ℙ.R : A)) (app (i s) n) u) (col P.x)
  have hgg : ∀ u, u ∈ gg ↔ ∃ q, q ∈ G ∧ u = P.cX q := fun u => by
    have h4 : ∀ q : P.X, (∃ n, n ∈ (omega : V) ∧ Le (i (ℙ.P : A)) (i (ℙ.R : A)) (app (i s) n) (i (q : A))) ↔ q ∈ G := fun q => by
      rw [hG, ← i.map_omega, i.exists_mem]; simp only [← i.map_app, i.le_iff]
    rw [show gg = repl (sep P.x _) _ from rfl, mem_repl]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [mem_sep] at ha
      obtain ⟨a, rfl⟩ := P.of_mem_x a ha.1
      exact ⟨⟨a, P.mem_x.1 ha.1⟩, (h4 ⟨a, P.mem_x.1 ha.1⟩).1 ha.2, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨i (q : A), (mem_sep).2 ⟨P.mem_x.2 q.2, (h4 q).2 hq⟩, rfl⟩
  have hgg' : ∀ q, P.cX q ∈ gg ↔ q ∈ G := fun q => by
    rw [hgg]; exact ⟨fun ⟨q', h, h'⟩ => P.cX.inj h' ▸ h, fun h => ⟨q, h, rfl⟩⟩
  let e : EndEmb G.Ext V := Generic.evEmb P.cX hgg'
  have hechk : ∀ z, e (G.chkEmb z) = P.cX z := fun z => Generic.evEmb_chk P.cX hgg' z
  have hegen : e G.gen = gg := e.eq_of fun u => by
    rw [hgg]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨G.val (chk q), G.chk_mem_gen.2 hq, (hechk q).symm⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hw
      exact ⟨p, hp, hechk p⟩
  have hz : z ∈ Rl P.Y := P.mem_Rl_Y.2 (mem_Rl.2 hzR)
  have hzV := mem_Rl.1 (P.cY_mem_Rl.2 hz)
  -- the real given by the name is `z`
  have hop : ∀ a b : P.X, ((opair a b : P.X) : A) = opair (a : A) b := fun a b =>
    UT.map_eq (f := fun _ c => opair (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![a, b]
  have hval : ∀ k : P.X, k ∈ (omega : P.X) → ∃ m q : P.X, m ∈ (omega : P.X) ∧ app (P.cY z) (P.cX k) = P.cX m ∧ q ∈ G ∧ opair q (opair k m) ∈ t := fun k hk => by
    have hk' := P.mem_omega_X.1 hk
    have h5 := hzR.app_mem hk'
    let m : P.X := ⟨app (z : A) k, P.omega_sub h5⟩
    have hm : m ∈ (omega : P.X) := P.mem_omega_X.2 h5
    obtain ⟨n, hn, h6⟩ := hdc k hk'
    obtain ⟨q, h7, h8⟩ := (UP.map_iff (P := fun _ c => NameSpace.Dec (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) (by prove_up) (Sub.inc P.X) ![ℙ.P, ℙ.R, t, k, m, ⟨_, hsX n hn⟩]).1 h6
    have h9 : ((app z (⟨k, P.le k.2⟩ : P.Y) : P.Y) : A) = m := UT.map_eq (f := fun _ c => app (c 0) (c 1)) (by prove_up) (Sub.inc P.Y) ![z, ⟨k, P.le k.2⟩]
    refine ⟨m, q, hm, ?_, ⟨n, hn, hle.1 h7⟩, h8⟩
    rw [P.cX_nat hk, P.cX_nat hm, ← P.cY_nat (n := ⟨k, P.le k.2⟩) hk', ← P.cY.map_app, P.cY_nat (h9 ▸ h5), h9]
  refine ⟨G, e, hechk, fun p hp => ⟨∅, empty_mem_omega, by rw [hp]; exact hpo.refl (hds _ empty_mem_omega).2.1⟩, ?_⟩
  rw [EndEmb.map_rdn, hechk, hegen]
  refine ext fun u => ?_
  rw [NameSpace.rdn, mem_sep, hzV.mem_iff]
  constructor
  · rintro ⟨h5, q, hq, h6⟩
    obtain ⟨q, hqG, rfl⟩ := (hgg q).1 hq
    obtain ⟨k, m, hk, -, rfl⟩ := mem_prod.1 h5
    obtain ⟨k, hk', rfl⟩ := P.exists_nat hk
    refine ⟨P.cX k, hk, ?_⟩
    obtain ⟨m', q', hm', h7, hq', h8⟩ := hval k hk'
    obtain ⟨q'', w, h9, h10, h11⟩ := P.cX.opair_mem.1 h6
    obtain rfl := P.cX.inj h10
    obtain ⟨k'', m'', rfl, h12, rfl⟩ := P.cX.opair_eq h11.symm
    obtain rfl := P.cX.inj h12
    obtain ⟨r, -, h13, h14⟩ := G.dir hqG hq'
    have h15 := hcoh.2 r q q' k m'' m' (hle.1 h13) (hle.1 h14) (by have := Sub.coe_mem.2 h9; rwa [hop, hop] at this) (by have := Sub.coe_mem.2 h8; rwa [hop, hop] at this)
    rw [h7, Subtype.ext h15]
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨k, hk', rfl⟩ := P.exists_nat hk
    obtain ⟨m, q, hm, h5, hq, h6⟩ := hval k hk'
    refine ⟨opair_mem_prod.2 ⟨hk, hzV.app_mem hk⟩, P.cX q, (hgg' q).2 hq, ?_⟩
    rw [h5, ← P.cX.map_opair, ← P.cX.map_opair, P.cX.mem_iff]
    exact h6

/-- **(8)** If the trace of `X` on `V_{ρ+1}` is missed by the tree `T`, then the collapse of `Y` has a real in the projection of the image of `T` that is not in the projection of the collapse
of `T`. -/
theorem exists_mem_proj {T α ρ : P.X} (hT : IsTreeOn T α) (hα : IsOrd α) (hρ : IsLim ρ) (hρl : ρ ∈ P.lX) (h : P.tr (Vs (succ (ρ : A))) ∈ missP (T : A) α ρ) :
    ∃ z : P.Y, z ∈ Rl P.Y ∧ P.cY z ∈ proj (P.cY (P.j T)) (P.cY (P.j α)) ∧ P.cY z ∉ proj (P.cX T) (P.cX α) := by
  have hρA : IsLim (ρ : A) := (UP.map_iff (P := fun _ c => IsLim (c 0)) (by prove_up) (Sub.inc P.X) ![ρ]).2 hρ
  have hsρ := P.isLim_l.2.2 _ (Sub.coe_mem.2 hρl)
  have hVX : Vs (succ (ρ : A)) ∈ P.X := Sub.Vs_mem (Sub.succ_mem ρ.2)
  let v : P.Y := ⟨P.tr (Vs (succ (ρ : A))), P.tr_mem _ hVX (Vs_mem_Vs P.isLim_l hsρ)⟩
  obtain ⟨-, -, h1⟩ := mem_missP.1 h
  obtain ⟨P₀, R, τ, s, z, h2⟩ := (UP.map_iff (P := fun _ c => ∃ P R τ s y, NameSpace.IsMiss (c 0) (c 1) (c 2) (c 3) P R τ s y) (by prove_up) (Sub.inc P.Y)
    ![P.j T, P.j α, P.j ρ, v]).1 h1
  have h3 : NameSpace.IsMiss (T : A) α ρ v P₀ R τ s z := (UP.map_iff (P := fun _ c => NameSpace.IsMiss (c 0) (c 1) (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8)) (by prove_up)
    (Sub.inc P.Y) ![P.j T, P.j α, P.j ρ, v, P₀, R, τ, s, z]).2 h2
  have hvX : ∀ {a : A}, a ∈ (v : A) → a ∈ P.X := fun h => (P.mem_tr.1 h).2
  -- the poset, the name and the first condition are elements of `X`
  let Q : P.X := ⟨P₀, hvX h3.P_mem.1⟩
  let S : P.X := ⟨R, hvX h3.R_mem.1⟩
  let t : P.X := ⟨τ, hvX h3.τ_mem⟩
  let p₀ : P.X := ⟨app (s : A) ∅, hvX (h3.func.app_mem empty_mem_omega)⟩
  let ℙ : ForcingNotion P.X := ⟨Q, S, (UP.map_iff (P := fun _ c => IsPoset (c 0) (c 1)) (by prove_up) (Sub.inc P.X) ![Q, S]).1 h3.poset⟩
  have hzA := mem_proj.1 h3.mem
  obtain ⟨G, e, hechk, hG, key⟩ := P.exists_generic_of_seq (ℙ := ℙ) (t := t) (z := z) hρA h3.P_mem.2 h3.coh h3.func h3.desc h3.meets h3.dec hzA.1
  have havoid : NameSpace.AvP ℙ.P ℙ.R t T α p₀ :=
    (UP.map_iff (P := fun _ c => NameSpace.AvP (c 0) (c 1) (c 2) (c 3) (c 4) (c 5)) (by prove_up) (Sub.inc P.X) ![Q, S, t, T, α, p₀]).1 h3.avoid
  have h4 := (NameSpace.notMem_proj_rdn_iff G).2 ⟨p₀, hG p₀ rfl, havoid⟩
  refine ⟨z, P.mem_Rl_Y.2 (mem_Rl.2 hzA.1), ?_, fun h5 => h4 ?_⟩
  · have h5 : z ∈ proj (P.j T) (P.j α) := (UP.map_iff (P := fun _ c => c 0 ∈ proj (c 1) (c 2)) (by prove_up) (Sub.inc P.Y) ![z, P.j T, P.j α]).1 h3.mem
    exact (P.cY.mem_proj_iff_of_ord (P.isTreeOn_j hT) (.of_ord (P.isOrd_j hα))).2 h5
  · rw [← e.mem_proj_iff_of_ord (G.chkEmb.isTreeOn hT) (.of_ord (G.chkEmb.isOrd_iff.2 hα)), hechk, hechk, key]
    exact h5

end HullPair

/-! ### Levels of the hierarchy at an inaccessible cardinal -/

section Levels

variable {V : Type u} [L.Structure V]

theorem IsInacc.isLim [IsZF V] {μ : V} (hμ : IsInacc μ) : IsLim μ := hμ.1.1

/-- The level `V_μ` at an inaccessible cardinal satisfies ZF. -/
theorem IsInacc.isZFs_Vs [IsZFC V] {μ : V} (hμ : IsInacc μ) : IsZFs (Vs μ) := by
  have hl := hμ.isLim
  have hsub : ∀ {x y : V}, x ⊆ y → y ∈ Vs μ → x ∈ Vs μ := fun h hy => isTrans_mem_Vs hl h hy
  refine ⟨isTrans_Vs hl.1, ⟨omega, ord_mem_Vs hl hμ.smallCard.2.1, empty_mem_omega, fun x hx => succ_mem_omega hx⟩, fun x y hx hy => upair_mem_Vs hl hx hy,
    fun x hx => sUnion_mem_Vs hl hx, fun x hx => hsub (fun y hy => mem_power.2 ((mem_sep).1 hy).2) (power_mem_Vs hl hx), fun D _ =>
      ⟨fun a ha => hsub (fun z hz => (mem_inter.1 hz).1) ha, fun a ha h => ?_⟩⟩
  obtain ⟨f, -, hf⟩ := exists_fn (R := fun x y => y ∈ Vs μ ∧ opair x y ∈ D) a h
  refine ⟨repl a (app f), hμ.smallCard.mem_Vs (SmallCard.repl (by prove_def) (hμ.sizeLt_of_mem ha)) fun z hz => ?_, fun x hx => ⟨app f x, (mem_repl).2 ⟨x, hx, rfl⟩, (hf x hx).2⟩⟩
  obtain ⟨x, hx, rfl⟩ := (mem_repl).1 hz
  exact (hf x hx).1

/-- **The level `V_μ` at an inaccessible cardinal is a model of ZFC.** -/
theorem IsInacc.isZFC_Vs [IsZFC V] {μ : V} (hμ : IsInacc μ) : IsZFC (setSub (Vs μ)) := by
  have hl := hμ.isLim
  have := hμ.isZFs_Vs.isZF
  have hco : ∀ {x y : setSub (Vs μ)}, (x : V) ∈ (y : V) ↔ x ∈ y := SetModel.coe_mem_coe
  have hT := isTrans_Vs hl.1
  refine { choice := fun a h1 h2 => ?_ }
  obtain ⟨c, hc⟩ := IsZFC.choice (a : V) (fun x hx => by
    obtain ⟨y, hy⟩ := h1 ⟨x, hT _ a.2 x hx⟩ (hco.1 hx); exact ⟨y, hco.2 hy⟩) fun x y hx hy ⟨z, hz, hz'⟩ =>
      congrArg Subtype.val (h2 ⟨x, hT _ a.2 x hx⟩ ⟨y, hT _ a.2 y hy⟩ (hco.1 hx) (hco.1 hy) ⟨⟨z, hT _ (hT _ a.2 x hx) z hz⟩, hco.1 hz, hco.1 hz'⟩)
  refine ⟨⟨c ∩ sUnion (a : V), isTrans_mem_Vs hl (fun z hz => (mem_inter.1 hz).2) (sUnion_mem_Vs hl a.2)⟩, fun x hx => ?_⟩
  obtain ⟨y, hy⟩ := hc x (hco.2 hx)
  have hyx := ((hy y).2 rfl).2
  refine ⟨⟨y, hT _ x.2 y hyx⟩, fun z => ?_⟩
  rw [Subtype.ext_iff, ← hy, ← hco, ← hco]
  exact ⟨fun h => ⟨(mem_inter.1 h.1).1, h.2⟩, fun h => ⟨mem_inter.2 ⟨h.1, mem_sUnion.2 ⟨x, hco.2 hx, h.2⟩⟩, h.2⟩⟩

theorem full_setEmb_Vs [IsZF V] {μ : V} (hμ : IsLim μ) : (setEmb (isTrans_Vs hμ.1)).Full := fun w u hu => ⟨⟨u, isTrans_mem_Vs hμ hu w.2⟩, rfl⟩

end Levels

/-! ### The conditions of the countable tower in full models -/

section FullTower

variable {W U : Type u} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] {e : EndEmb W U}

theorem EndEmb.predense_iff (e : EndEmb W U) {P D : W} : Predense (e P) (e D) ↔ Predense P D := by
  unfold Predense
  rw [e.subset_iff, e.forall_mem]
  simp only [e.exists_mem, e.pr_iff]

theorem EndEmb.Full.map_condQ (he : e.Full) {η : W} (hη : IsOrd η) : e (condQ η) = condQ (e η) := by
  rw [condQ, e.map_sep (P' := fun a => IsStat a ∧ ∀ x, x ∈ a → x ≼ᶜ omega) fun w _ => ?_, he.map_Vs hη, condQ]
  rw [he.isStat_iff, e.forall_mem]
  simp only [← e.map_omega, he.leC_iff]

end FullTower

/-! ### Submodels of a set -/

section Algebra

variable {V : Type u} [L.Structure V] [IsZF V] {B g c : V}

/-- The elements in `M` of an elementary submodel of `(B, ∈, g, c)` form an elementary submodel of `(M, ∈)`, if `M` is an element of the submodel. -/
noncomputable def SkClosed.trace (hB : IsAlg B g c) {X : V → Prop} (hX : SkClosed B g c X) {M : V} (hM : X M) : L.ElementarySubstructure (setSub M) :=
  Substructure.toElementarySubstructure ⟨{x | X (x : V)}, fun f => f.elim⟩ fun n φ x a ha => by
    have hd : (default : Empty → setSub M) = Empty.elim := Subsingleton.elim _ _
    rw [hd] at ha ⊢
    let c' : Fin n → V := fun i => ((x i : setSub M) : V)
    have hs : ∀ u : setSub M, (Fin.snoc c' (u : V) : Fin (n + 1) → V) = fun i => ((Fin.snoc (fun i => (x i : setSub M)) u : Fin (n + 1) → setSub M) i : V) := fun u => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [c']
    obtain ⟨v, hv, hv'⟩ := exists_tup_proj hB M (n + 1)
    let d : Fin (n + 1) → V := Fin.snoc c' M
    have hdX : ∀ i, X (d i) := fun i => by
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa [d] using hM
      · have h1 : X ((x i : setSub M) : V) := (x i).2
        rw [show d (Fin.castSucc i) = ((x i : setSub M) : V) by simp [d, c'] ]; exact h1
    have e1 : v (Fin.last n) (SetModel.tup M d) = M := by rw [hv']; simp [d]
    have e2 : (fun i => v (Fin.castSucc i) (SetModel.tup M d)) = c' := funext fun i => by rw [hv']; simp [d]
    obtain ⟨u, hu, hu', h⟩ := hX.exists_mem hB (P := fun x u => u ∈ v (Fin.last n) x ∧ RIn (v (Fin.last n) x) φ (Fin.snoc (fun i => v (Fin.castSucc i) x) u))
      (SkP.and hB (SkP.mem hB (SkF.snd hB .id) (SkF.comp hB (hv _) (SkF.fst hB .id))) ((SkP.rIn hB φ (A := fun z => v (Fin.last n) (pfst z))
        (v := Fin.snoc (fun i z => v (Fin.castSucc i) (pfst z)) psnd) (SkF.comp hB (hv _) (SkF.fst hB .id)) fun i => by
          refine Fin.lastCases ?_ (fun i => ?_) i
          · simpa using SkF.snd hB .id
          · simpa using SkF.comp hB (hv _) (SkF.fst hB .id)).congr fun z _ =>
            iff_of_eq (congrArg _ (funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp))))
      (hX.tup hM d hdX) (by
        refine ⟨a, hB.trans _ (hX.subset _ hM) _ a.2, by rw [e1]; exact a.2, ?_⟩
        rw [e1, e2, hs, rIn_iff]; exact ha)
    rw [e1] at hu' h
    rw [e2, hs ⟨u, hu'⟩, rIn_iff] at h
    exact ⟨⟨⟨u, hu'⟩, hu⟩, h⟩

theorem SkClosed.mem_trace (hB : IsAlg B g c) {X : V → Prop} (hX : SkClosed B g c X) {M : V} (hM : X M) {x : setSub M} : x ∈ hX.trace hB hM ↔ X (x : V) := Iff.rfl

section Lim

variable {l : V} (hl : IsLim l) (hB : IsAlg (Vs l) g c) {F G : V → V}

include hl hB

theorem SkF.inter (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) : SkF (Vs l) g c fun x => F x ∩ G x := by
  have key : SkF (Vs l) g c fun p => pfst p ∩ psnd p := by
    refine SkF.of_graph hB (fun x hx => isTrans_mem_Vs hl (fun z hz => (mem_inter.1 hz).1) (hB.pfst_mem hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ w ∈ pfst (pfst z) ∧ w ∈ psnd (pfst z))).congr
      fun z hz => ⟨fun h w _ => by rw [h, mem_inter], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, mem_inter]
    · exact iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h')) fun h' => hw (hB.trans _ (hB.pfst_mem (hB.pfst_mem hz)) w (mem_inter.1 h').1)
  simpa using key.comp hB (hF.pair hG)

theorem SkF.union (hF : SkF (Vs l) g c F) (hG : SkF (Vs l) g c G) : SkF (Vs l) g c fun x => F x ∪ G x := by
  have key : SkF (Vs l) g c fun p => pfst p ∪ psnd p := by
    refine SkF.of_graph hB (fun x hx => union_mem_Vs hl (hB.pfst_mem hx) (hB.psnd_mem hx)) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ w ∈ pfst (pfst z) ∨ w ∈ psnd (pfst z))).congr
      fun z hz => ⟨fun h w _ => by rw [h, mem_union], fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, mem_union]
    · refine iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h')) fun h' => hw ?_
      rcases mem_union.1 h' with h' | h'
      · exact hB.trans _ (hB.pfst_mem (hB.pfst_mem hz)) w h'
      · exact hB.trans _ (hB.psnd_mem (hB.pfst_mem hz)) w h'
  simpa using key.comp hB (hF.pair hG)

theorem SkF.power (hF : SkF (Vs l) g c F) : SkF (Vs l) g c fun x => SetModel.power (F x) := by
  have key : SkF (Vs l) g c SetModel.power := by
    refine SkF.of_graph hB (fun x hx => power_mem_Vs hl hx) ?_
    refine (by prove_sk : SkP (Vs l) g c fun z => ∀ w, w ∈ Vs l → (w ∈ psnd z ↔ ∀ t, t ∈ Vs l → t ∈ w → t ∈ pfst z)).congr
      fun z hz => ⟨fun h w hw => by rw [h, mem_power]; exact ⟨fun h t _ => h t, fun h t ht => h t (hB.trans _ hw t ht) ht⟩, fun h => ext fun w => ?_⟩
    by_cases hw : w ∈ Vs l
    · rw [h w hw, mem_power]; exact ⟨fun h t ht => h t (hB.trans _ hw t ht) ht, fun h t _ => h t⟩
    · exact iff_of_false (fun h' => hw (hB.trans _ (hB.psnd_mem hz) w h')) fun h' => hw (isTrans_mem_Vs hl (mem_power.1 h') (hB.pfst_mem hz))
  exact key.comp hB hF

end Lim

end Algebra

/-! ### Existence -/

section Exists

variable {V : Type u} [L.Structure V] [IsZFC V]

/-- The hull of an elementary submodel `X` by the traces of its sets of rank below `l`. Each trace is paired with a parameter from `X`. -/
theorem isElem_hul_traces {Λ g c X l : V} (hΛ : IsLim Λ) (hl : IsLim l) (hB : IsAlg (Vs Λ) g c) (hX : IsElem (Vs Λ) g c X) (h0 : ∅ ∈ X) :
    IsElem (Vs Λ) g c (hul (Vs Λ) g c X (repl (prod X (X ∩ Vs l)) fun p => opair (pfst p) (X ∩ psnd p))) := by
  have hZ : ∀ {z}, z ∈ (repl (prod X (X ∩ Vs l)) fun p => opair (pfst p) (X ∩ psnd p)) ↔ ∃ q w, q ∈ X ∧ (w ∈ X ∧ w ∈ Vs l) ∧ z = opair q (X ∩ w) := fun {z} => by
    rw [mem_repl]
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hp
      exact ⟨q, w, hq, mem_inter.1 hw, by simp⟩
    · rintro ⟨q, w, hq, hw, rfl⟩
      exact ⟨opair q w, opair_mem_prod.2 ⟨hq, mem_inter.2 hw⟩, by simp⟩
  have hsk := isElem_iff.1 hX
  refine isElem_hul hB hX (fun z hz => ?_) ⟨_, hZ.2 ⟨∅, ∅, h0, ⟨h0, ord_mem_Vs hl (empty_mem_lim hl)⟩, rfl⟩⟩ fun y y' hy hy' => ?_
  · obtain ⟨q, w, hq, hw, rfl⟩ := hZ.1 hz
    exact hB.opair_mem _ _ (hX.1 q hq) (isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w hw.1))
  · obtain ⟨q, w, hq, hw, rfl⟩ := hZ.1 hy
    obtain ⟨q', w', hq', hw', rfl⟩ := hZ.1 hy'
    have h1 : w ∪ w' ∈ X := by simpa using hsk.skF (SkF.union hΛ hB (SkF.fst hB .id) (SkF.snd hB .id)) (hsk.opair _ _ hw.1 hw'.1)
    refine ⟨_, hZ.2 ⟨opair (opair q w) (opair q' w'), w ∪ w', hsk.opair _ _ (hsk.opair _ _ hq hw.1) (hsk.opair _ _ hq' hw'.1), ⟨h1, union_mem_Vs hl hw.2 hw'.2⟩, rfl⟩,
      fun z => opair (pfst (pfst (pfst z))) (psnd z ∩ psnd (pfst (pfst z))), fun z => opair (pfst (psnd (pfst z))) (psnd z ∩ psnd (psnd (pfst z))),
      SkF.pair (by prove_sk) (SkF.inter hΛ hB (by prove_sk) (by prove_sk)), SkF.pair (by prove_sk) (SkF.inter hΛ hB (by prove_sk) (by prove_sk)), ?_, ?_⟩
    · simp only [pfst_opair, psnd_opair]
      exact congrArg _ (ext fun u => by simp only [mem_inter, mem_union]; tauto)
    · simp only [pfst_opair, psnd_opair]
      exact congrArg _ (ext fun u => by simp only [mem_inter, mem_union]; tauto)

omit [IsZFC V] in
/-- The supremum of an increasing sequence of limit ordinals is a limit ordinal. -/
theorem isLim_of_sup [IsZF V] {δ l : V} (hlim : ∀ n, n ∈ (omega : V) → IsLim (app δ n)) (hinc : ∀ n, n ∈ (omega : V) → app δ n ∈ app δ (succ n))
    (hsup : ∀ ξ, ξ ∈ l ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app δ n) : IsLim l := by
  refine ⟨?_, ⟨_, (hsup _).2 ⟨_, succ_mem_omega empty_mem_omega, hinc _ empty_mem_omega⟩⟩, fun ξ hξ => ?_⟩
  · have : l = bigU omega (app δ) := ext fun ξ => by rw [hsup, mem_bigU (by prove_def)]
    rw [this, bigU]
    refine isOrd_sUnion fun x hx => ?_
    obtain ⟨n, hn, rfl⟩ := (mem_repl).1 hx
    exact (hlim n hn).1
  · obtain ⟨n, hn, h⟩ := (hsup ξ).1 hξ
    exact (hsup _).2 ⟨n, hn, (hlim n hn).2.2 ξ h⟩

/-- **A hull pair from a countable submodel.** Let `X` be a countable elementary submodel of `V_Λ` that captures the predense sets in `X` of the countable towers at the `δ_n`, with `V_μ ∈ X`. Its trace on
`V_μ` is the first submodel of a hull pair of submodels of `V_μ`. -/
theorem exists_hullPair_of {μ : V} (hμ : IsInacc μ) [IsZF (setSub (Vs μ))] {δ l b c₀ : setSub (Vs μ)} {Λ g c X : V} (hΛ : IsLim Λ) (hB : IsAlg (Vs Λ) g c)
    (hX : IsElem (Vs Λ) g c X) (hXω : X ≼ᶜ omega) (hpX : opair (opair (δ : V) l) (opair (Vs μ) (opair (b : V) c₀)) ∈ X) (hXb : X ∩ sUnion (b : V) ∈ (b : V))
    (hcap : ∀ n, n ∈ (omega : V) → CapturesAll (condQ (app (δ : V) n)) X) (hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ⊆ app (δ : V) (succ n)) (hl : IsLim (l : V)) (hωl : omega ∈ (l : V))
    (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n) :
    ∃ P : HullPair (setEmb (isTrans_Vs hμ.isLim.1)) δ l, b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hμl := hμ.isLim
  have hT := isTrans_Vs hμl.1
  have he : (setEmb hT).Full := full_setEmb_Vs hμl
  have hlO := hl.1
  have hlO' : IsOrd l := (setEmb hT).isOrd_iff.1 hlO
  have hsk := isElem_iff.1 hX
  have h1 := hsk.fst hB hpX
  have h2 := hsk.snd hB hpX
  simp only [pfst_opair, psnd_opair] at h1 h2
  have hδX : (δ : V) ∈ X := by simpa using hsk.fst hB h1
  have hlX : (l : V) ∈ X := by simpa using hsk.snd hB h1
  have hMX : Vs μ ∈ X := by simpa using hsk.fst hB h2
  have h3 := hsk.snd hB h2
  simp only [psnd_opair] at h3
  have hbX : (b : V) ∈ X := by simpa using hsk.fst hB h3
  have hcX : (c₀ : V) ∈ X := by simpa using hsk.snd hB h3
  have h0X : ∅ ∈ X := by
    have h := hsk.skF (F := fun _ => ∅) (SkF.of_graph hB (fun _ _ => ord_mem_Vs hΛ (empty_mem_lim hΛ))
      ((by prove_sk : SkP (Vs Λ) g c fun z => ∀ w, w ∈ Vs Λ → ¬ w ∈ psnd z).congr fun z hz =>
        ⟨fun h w _ => by rw [h]; exact notMem_empty w, fun h => eq_empty_iff.2 fun w hw => h w (hB.trans _ (hB.psnd_mem hz) w hw) hw⟩)) hδX
    exact h
  have hY := isElem_hul_traces hΛ hl hB hX h0X
  let Z : V := repl (prod X (X ∩ Vs l)) fun p => opair (pfst p) (X ∩ psnd p)
  have hZ : ∀ {q w}, q ∈ X → w ∈ X → w ∈ Vs (l : V) → opair q (X ∩ w) ∈ Z := fun {q w} hq hw hwl =>
    (mem_repl).2 ⟨opair q w, opair_mem_prod.2 ⟨hq, mem_inter.2 ⟨hw, hwl⟩⟩, by simp⟩
  have hZsub : Z ⊆ Vs Λ := fun z hz => by
    obtain ⟨p, hp, rfl⟩ := (mem_repl).1 hz
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hp
    simp only [pfst_opair, psnd_opair]
    exact hB.opair_mem _ _ (hX.1 q hq) (isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w (mem_inter.1 hw).1))
  have hskY := isElem_iff.1 hY
  change SkClosed (Vs Λ) g c fun x => x ∈ hul (Vs Λ) g c X Z at hskY
  have hXY : X ⊆ hul (Vs Λ) g c X Z := subset_hul_left hB hX.1 hZsub ⟨_, hZ h0X h0X (ord_mem_Vs hl (empty_mem_lim hl))⟩
  have hYω : hul (Vs Λ) g c X Z ≼ᶜ omega := by
    obtain ⟨ω₁, hω₁⟩ := exists_omega1 (V := V)
    have hXs := hω₁.sizeLt_iff.2 hXω
    exact hω₁.sizeLt_iff.1 (sizeLt_hul hω₁.smallCard hXs (SmallCard.repl (by prove_def) (hω₁.smallCard.prod hXs (SmallCard.subset (fun u hu => (mem_inter.1 hu).1) hXs))))
  have htr : ∀ w : setSub (Vs μ), X ∩ (w : V) ∈ Vs μ := fun w => isTrans_mem_Vs hμl (fun u hu => (mem_inter.1 hu).2) w.2
  have hVsl : ∀ w : setSub (Vs μ), w ∈ Vs l ↔ (w : V) ∈ Vs (l : V) := fun w => by
    have := he.map_Vs hlO'
    rw [setEmb_apply, setEmb_apply] at this
    rw [← this]; exact SetModel.coe_mem_coe.symm
  have hωc : ∀ n : setSub (Vs μ), n ∈ (omega : setSub (Vs μ)) → (n : V) ∈ (omega : V) := fun n hn => by
    have := (setEmb hT).map_omega
    rw [setEmb_apply] at this
    rw [← this]; exact SetModel.coe_mem_coe.2 hn
  have happ : ∀ f x : setSub (Vs μ), ((app f x : setSub (Vs μ)) : V) = app (f : V) (x : V) := fun f x => (setEmb hT).map_app f x
  have hsucc : ∀ x : setSub (Vs μ), ((succ x : setSub (Vs μ)) : V) = succ (x : V) := fun x => (setEmb hT).map_succ x
  have hsU : ∀ x : setSub (Vs μ), ((sUnion x : setSub (Vs μ)) : V) = sUnion (x : V) := fun x => (setEmb hT).map_sUnion x
  have hlim' : ∀ n : setSub (Vs μ), n ∈ (omega : setSub (Vs μ)) → IsLim (app δ n) := fun n hn => (setEmb hT).isLim_iff.1 (by
    rw [setEmb_apply, happ]; exact hlim _ (hωc n hn))
  refine ⟨{ X := hsk.trace hB hMX, Y := hskY.trace hB (hXY _ hMX), x := X ∩ Vs μ, y := hul (Vs Λ) g c X Z ∩ Vs μ, tr := fun w => ⟨X ∩ (w : V), htr w⟩,
            mem_x := fun {a} => by rw [setEmb_apply, mem_inter, and_iff_left (show (a : V) ∈ Vs μ from a.2)]; rfl
            mem_y := fun {a} => by rw [setEmb_apply, mem_inter, and_iff_left (show (a : V) ∈ Vs μ from a.2)]; rfl
            of_mem_x := fun u hu => ⟨⟨u, (mem_inter.1 hu).2⟩, rfl⟩
            of_mem_y := fun u hu => ⟨⟨u, (mem_inter.1 hu).2⟩, rfl⟩
            ctbl_x := (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hXω
            ctbl_y := (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hYω
            le := fun {a} ha => hXY _ ha
            δ_mem := hδX, l_mem := hlX, lim := hlim'
            inc := fun n hn => (setEmb hT).subset_iff.1 (by rw [setEmb_apply, setEmb_apply, happ, happ, hsucc]; exact hinc _ (hωc n hn))
            omega_mem_l := SetModel.coe_mem_coe.1 (by have := (setEmb hT).map_omega; rw [setEmb_apply] at this; rwa [this])
            sup := fun ξ => ?_
            mem_tr := fun {w z} => SetModel.coe_mem_coe.symm.trans (mem_inter.trans (and_comm.trans (and_congr SetModel.coe_mem_coe Iff.rfl)))
            ctbl_tr := fun w => he.leC_iff.1 (by rw [(setEmb hT).map_omega]; exact (leC_of_subset fun u hu => (mem_inter.1 hu).1).trans hXω)
            tr_mem := fun w hw hwl => ?_
            rep := fun z hz => ?_
            capture := fun n hn D hD hDp => ?_ }, hbX, hcX, SetModel.coe_mem_coe.1 (by
              show X ∩ ((sUnion b : setSub (Vs μ)) : V) ∈ (b : V)
              rw [hsU]; exact hXb)⟩
  · rw [← SetModel.coe_mem_coe, hsup, ← (setEmb hT).map_omega, (setEmb hT).exists_mem]
    simp only [setEmb_apply, ← happ, SetModel.coe_mem_coe]
  · have h := subset_hul_right hB hX.1 hZsub ⟨_, h0X⟩ _ (hZ h0X hw ((hVsl w).1 hwl))
    have h' := hskY.snd hB h
    simp only [psnd_opair] at h'
    exact h'
  · obtain ⟨f, hf, p, hp, y, hy, hz⟩ := mem_hul.1 (show (z : V) ∈ hul (Vs Λ) g c X Z from hz)
    obtain ⟨r, hr, rfl⟩ := (mem_repl).1 hy
    obtain ⟨q, w, hq, hw, rfl⟩ := mem_prod.1 hr
    simp only [pfst_opair, psnd_opair] at hz
    obtain ⟨hwX, hwl⟩ := mem_inter.1 hw
    have hlμ : (l : V) ∈ μ := by have h := (mem_Vs hμl.1).1 l.2; rwa [rk_ord hlO] at h
    have hwμ : w ∈ Vs μ := Vs_mono hlO hμl.1 (hμl.1.1 _ hlμ) w hwl
    obtain ⟨f', hf', h⟩ := SkF.app hB hf (G := fun x => opair (pfst (pfst x)) (opair (psnd (pfst x)) (psnd x))) (by prove_sk)
    have hpq := hsk.opair _ _ hp hq
    have hwΛ : X ∩ w ∈ Vs Λ := isTrans_mem_Vs hΛ (fun u hu => (mem_inter.1 hu).2) (hX.1 w hwX)
    have hz' : (z : V) = app f' (opair (opair p q) (X ∩ w)) := by
      rw [← h _ (hB.opair_mem _ _ (hX.1 _ hpq) hwΛ), hz]; simp
    have hpw : power w ∈ Vs μ := power_mem_Vs hμl hwμ
    have hF1 : cut f' (opair (opair p q) (opair (power w) (Vs μ))) ⊆ prod (power w) (Vs μ) := cut_subset _ _ _ _
    have hF2 : cut f' (opair (opair p q) (opair (power w) (Vs μ))) ∈ Vs μ := by
      refine hμ.smallCard.mem_Vs (SmallCard.subset (y := repl (power w) fun u => opair u (app f' (opair (opair p q) u))) (fun u hu => ?_) (SmallCard.repl (by prove_def) (hμ.sizeLt_of_mem hpw))) fun u hu => ?_
      · obtain ⟨v, hv, -, rfl⟩ := mem_cut.1 hu
        exact (mem_repl).2 ⟨v, hv, rfl⟩
      · obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 (hF1 u hu)
        exact opair_mem_Vs hμl (hT _ hpw a ha) hb
    refine ⟨⟨_, hF2⟩, ⟨w, hwμ⟩, hsk.cut hB hf' hpq (hsk.skF (SkF.power hΛ hB .id) hwX) hMX, hwX, (hVsl _).2 hwl, Subtype.ext ?_⟩
    rw [happ]
    show (z : V) = app (cut f' (opair (opair p q) (opair (power w) (Vs μ)))) (X ∩ w)
    rw [app_cut (mem_power.2 fun u hu => (mem_inter.1 hu).2) (hz' ▸ z.2), hz']
  · have h4 := (setEmb hT).predense_iff.2 hDp
    rw [he.map_condQ (hlim' n hn).1, setEmb_apply, setEmb_apply, happ] at h4
    obtain ⟨a, haD, haX, ha⟩ := hcap _ (hωc n hn) _ hD h4
    refine ⟨⟨a, hT _ D.2 a haD⟩, SetModel.coe_mem_coe.1 haD, haX, SetModel.coe_mem_coe.1 ?_⟩
    show X ∩ ((sUnion (⟨a, _⟩ : setSub (Vs μ)) : setSub (Vs μ)) : V) ∈ a
    rw [hsU]; exact ha

/-- The parameters of a hull pair of submodels of `V_μ` belong to `V_Λ`, for `Λ > μ`. -/
theorem hullPair_param_mem {μ Λ : V} (hμ : IsLim μ) (hΛ : IsLim Λ) (hμΛ : μ ∈ Λ) (δ l b c₀ : setSub (Vs μ)) :
    opair (opair (δ : V) l) (opair (Vs μ) (opair (b : V) c₀)) ∈ Vs Λ := by
  have h : ∀ x : setSub (Vs μ), (x : V) ∈ Vs Λ := fun x => Vs_mono hμ.1 hΛ.1 (hΛ.1.1 _ hμΛ) _ x.2
  exact opair_mem_Vs hΛ (opair_mem_Vs hΛ (h δ) (h l)) (opair_mem_Vs hΛ (Vs_mem_Vs hΛ hμΛ) (opair_mem_Vs hΛ (h b) (h c₀)))

/-- **Hull pairs exist.** Let `δ_0 < δ_1 < …` be Woodin cardinals (`IsWoodin.hasStrongEmb`) with the supremum `l`, below an inaccessible cardinal `μ`, and `b` a condition of the countable tower at `δ_0`.
There is a hull pair of submodels of `V_μ`, with a given parameter `c₀` in `X`, such that `b` belongs to the first filter. -/
theorem exists_hullPair {μ : V} (hμ : IsInacc μ) [IsZF (setSub (Vs μ))] {δ l b c₀ : setSub (Vs μ)} (hδ : ∀ n, n ∈ (omega : V) → HasStrongEmb (app (δ : V) n))
    (hinc : ∀ n, n ∈ (omega : V) → app (δ : V) n ∈ app (δ : V) (succ n)) (hsup : ∀ ξ, ξ ∈ (l : V) ↔ ∃ n, n ∈ (omega : V) ∧ ξ ∈ app (δ : V) n)
    (hb : (b : V) ∈ condQ (app (δ : V) ∅)) : ∃ P : HullPair (setEmb (isTrans_Vs hμ.isLim.1)) δ l, b ∈ P.X ∧ c₀ ∈ P.X ∧ P.tr (sUnion b) ∈ b := by
  have hμl := hμ.isLim
  have hlim : ∀ n, n ∈ (omega : V) → IsLim (app (δ : V) n) := fun n hn => (hδ n hn).1.1.1
  obtain ⟨Λ, hΛ, hμΛ, -⟩ := exists_add_omega hμl.1
  obtain ⟨g, c, X, hB, hX, hpX, hXω, hXb, hcap⟩ := exists_captureChain hδ hinc hΛ (Vs_mono hμl.1 hΛ.1 (hΛ.1.1 _ hμΛ) _ δ.2) hb (hullPair_param_mem hμl hΛ hμΛ δ l b c₀)
  have h0 := empty_mem_omega (V := V)
  exact exists_hullPair_of hμ hΛ hB hX hXω hpX hXb hcap hlim (fun n hn => (hlim _ (succ_mem_omega hn)).1.1 _ (hinc n hn)) (isLim_of_sup hlim hinc hsup)
    ((hsup _).2 ⟨_, h0, (hδ _ h0).1.smallCard.2.1⟩) hsup

end Exists

end SetModel
