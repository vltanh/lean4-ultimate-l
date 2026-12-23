module

public import UltimateL.Basic.SetTheory.LargeCardinals
public import UltimateL.Basic.SetTheory.BethFixed
public import UltimateL.Basic.SetTheory.Hessenberg

/-!
# Sets as models, and elementary embeddings between them

A set `M` is a structure `setSub M` for the language of set theory. For a limit ordinal `l > ω` the structure `setSub (Vs l)` satisfies
Zermelo set theory (`isZT_Vs`). `SetEmb j M N` says that `j` is an elementary embedding of `M` in `N` for the formulas of the language. An
internal elementary embedding (`IsElemEmb`) has this property (`IsElemEmb.setEmb`). It makes `j` an elementary embedding of structures
(`SetEmb.emb`).
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

section Structure

variable {V : Type u} [L.Structure V] {n : ℕ}

/-- The set `M`, as a structure. -/
def setSub (M : V) : L.Substructure V := classSub fun x => x ∈ M

@[simp] theorem mem_setSub {M x : V} : x ∈ setSub M ↔ x ∈ M := Iff.rfl

/-- The inclusion of a transitive set in the universe. -/
def setEmb {M : V} (hM : IsTrans M) : EndEmb (setSub M) V := classEmb fun x y hx hy => hM x hx y hy

@[simp] theorem setEmb_apply {M : V} (hM : IsTrans M) (x : setSub M) : setEmb hM x = x := rfl

/-- Truth in the structure `M`. -/
theorem rIn_iff {M : V} (φ : L.BoundedFormula Empty n) : ∀ c : Fin n → setSub M,
    RIn M φ (fun i => (c i : V)) ↔ φ.Realize Empty.elim c := by
  have ht : ∀ {n : ℕ} (t : L.Term (Empty ⊕ Fin n)) (c : Fin n → setSub M),
      tv t (fun i => (c i : V)) = ((tv t c : setSub M) : V) := fun t c => by
    cases t with
    | var x =>
      cases x with
      | inl e => exact e.elim
      | inr i => rfl
    | func f _ => exact f.elim
  induction φ with
  | falsum => exact fun _ => Iff.rfl
  | equal s t =>
    intro c
    change tv s _ = tv t _ ↔ tv s c = tv t c
    rw [ht, ht]
    exact Subtype.val_injective.eq_iff
  | rel r ts =>
    cases r
    intro c
    change tv (ts 0) _ ∈ tv (ts 1) _ ↔ _
    rw [ht, ht]
    refine SetModel.coe_mem_coe.trans (iff_of_eq (congrArg (Structure.RelMap (L := L) (M := setSub M) Rel.mem) (funext fun i => ?_)))
    match i with
    | 0 => rfl
    | 1 => rfl
  | imp φ ψ ih₁ ih₂ => exact fun c => (imp_congr (ih₁ c) (ih₂ c)).trans BoundedFormula.realize_imp.symm
  | @all n φ ih =>
    intro c
    rw [BoundedFormula.realize_all]
    have hs : ∀ x : setSub M, (Fin.snoc (fun i => (c i : V)) (x : V) : Fin (n + 1) → V) =
        fun i => ((Fin.snoc c x : Fin (n + 1) → setSub M) i : V) := fun x => by
      funext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    exact ⟨fun h x => (ih _).1 (hs x ▸ h x x.2), fun h x hx => by
      have := (ih _).2 (h ⟨x, hx⟩)
      rwa [← hs] at this⟩

/-- Truth in a set is definable. -/
theorem DP.rIn (φ : L.BoundedFormula Empty n) {m : ℕ} {f : (Fin m → V) → V} {v : Fin n → (Fin m → V) → V} (hf : DT f)
    (hv : ∀ i, DT (v i)) : DP fun c => RIn (f c) φ fun i => v i c := by
  have h := (DP2.rIn (V := V) (W := V) φ (m := n + 1) (.var (Fin.last n)) fun i => .var i.castSucc).dp
  refine (h.subst (t := Fin.snoc (fun i => v i) f) (Fin.lastCases (by simpa using hf) fun i => by simpa using hv i)).congr fun c => ?_
  simp

end Structure

/-- A model with the laws of Zermelo set theory satisfies the theory `ZT`. -/
theorem models_ZT {V : Type u} [L.Structure V] [IsZT V] : V ⊨ ZT := by
  refine (Theory.model_iff _).2 ?_
  rintro φ (h | ⟨⟨n, φ⟩, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [axExt, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.ext (V := V)
    · simpa [axPair, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.pair (V := V)
    · simpa [axUnion, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.union (V := V)
    · simpa [axPower, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.power (V := V)
    · simpa [axInf, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.infinity (V := V)
    · simpa [axFound, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZ.foundation (V := V)
    · simpa [axTrans, Sentence.Realize, Formula.Realize, Fin.snoc] using IsZT.trans (V := V)
  · refine (realize_axSep φ).2 fun c a => ?_
    have h := (DP.of_formula (V := V) φ).subst (t := fun (i : Fin (n + 1)) (x : Fin 1 → V) => (Fin.snoc c (x 0) : Fin (n + 1) → V) i)
      (Fin.lastCases (by simpa using DT.var 0) fun i => by simpa using DT.const (c i))
    exact IsZ.sep (fun x => φ.Realize Empty.elim (Fin.snoc c x)) h a

/-- An elementary extension of a model of Zermelo set theory is a model of Zermelo set theory. -/
theorem IsZT.of_emb {V : Type u} {W : Type v} [L.Structure V] [L.Structure W] [IsZT V] (e : V ↪ₑ[L] W) : IsZT W := by
  have h : W ⊨ ZT := (e.theory_model_iff ZT).1 models_ZT
  infer_instance

section Embeddings

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- `j` is an elementary embedding of `(M, ∈)` in `(N, ∈)`, for the formulas of the language. -/
structure SetEmb (j M N : V) : Prop where
  func : IsFunc j M N
  rIn : ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (c : Fin n → V), (∀ i, c i ∈ M) → (RIn N φ (fun i => app j (c i)) ↔ RIn M φ c)

theorem cmp_sq {j M N : V} (hj : IsFunc j M N) : ∀ {n : ℕ} {c : Fin n → V}, (∀ i, c i ∈ M) → cmp j (sq c) = sq fun i => app j (c i) := by
  intro n c hc
  have h1 := isFunc_sq hc
  have h2 : IsFunc (sq fun i => app j (c i)) (num n) N := isFunc_sq fun i => hj.app_mem (hc i)
  have h3 : ∀ {n : ℕ} {i : V}, i ∈ (num n : V) → ∃ k : Fin n, i = num k := fun {n} => by
    induction n with
    | zero => exact fun h => (notMem_empty _ h).elim
    | succ n ih =>
      intro i hi
      rcases mem_succ.1 hi with h | h
      · obtain ⟨k, rfl⟩ := ih h; exact ⟨k.castSucc, rfl⟩
      · exact ⟨Fin.last n, h⟩
  refine IsFn.ext (x := num n) ?_ h2.isFn fun i hi => ?_
  · rw [cmp, h1.dom_eq]; exact isFn_lam _
  · obtain ⟨k, rfl⟩ := h3 hi
    rw [cmp, h1.dom_eq, app_lam hi, app_sq hc, app_sq fun i => hj.app_mem (hc i)]

theorem IsElemEmb.setEmb {j M N : V} (h : IsElemEmb j M N) : SetEmb j M N where
  func := h.1
  rIn φ c hc := by
    rw [← sq_mem_Sat φ hc, ← sq_mem_Sat φ fun i => h.1.app_mem (hc i), ← cmp_sq h.1 hc]
    exact (h.2 _ (code_mem_Vs φ) _ (sq_mem_FinSeq hc)).symm

/-- An elementary embedding of a set in a set, as an elementary embedding of structures. -/
noncomputable def SetEmb.emb {j M N : V} (h : SetEmb j M N) : setSub M ↪ₑ[L] setSub N where
  toFun x := ⟨app j x, h.func.app_mem x.2⟩
  map_formula' n φ c := by
    have key : ∀ {W : Type u} [L.Structure W] (c : Fin n → W),
        (BoundedFormula.relabel Sum.inr φ : L.BoundedFormula Empty n).Realize Empty.elim c ↔ φ.Realize c :=
      fun c => Formula.realize_relabel_sumInr φ
    refine (key _).symm.trans (Iff.trans ?_ (key _))
    rw [← rIn_iff, ← rIn_iff]
    exact h.rIn _ _ fun i => (c i).2

@[simp] theorem SetEmb.emb_coe {j M N : V} (h : SetEmb j M N) (x : setSub M) : (h.emb x : V) = app j x := rfl

/-- For a limit ordinal `l > ω`, the set `V_l` is a model of Zermelo set theory. -/
theorem isZT_Vs {l : V} (hl : IsLim l) (hω : omega ∈ l) : IsZT (setSub (Vs l)) := by
  have hT := isTrans_Vs hl.1
  let e := setEmb hT
  have hsub : ∀ {x y : V}, x ⊆ y → y ∈ Vs l → x ∈ Vs l := fun h hy => isTrans_mem_Vs hl h hy
  have hext : ∀ {x : setSub (Vs l)} {P : V → Prop}, (∀ z, z ∈ (x : V) ↔ P z) → ∀ z : setSub (Vs l), z ∈ x ↔ P z :=
    fun h z => SetModel.coe_mem_coe.symm.trans (h z)
  refine { ext := fun x y h => Subtype.ext (SetModel.ext fun z => ?_), pair := fun x y => ?_, union := fun x => ?_, power := fun x => ?_,
           infinity := ?_, foundation := fun x h => ?_, sep := fun P hP a => ?_, trans := fun x => ?_ }
  · constructor
    · exact fun hz => SetModel.coe_mem_coe.2 ((h ⟨z, hT _ x.2 z hz⟩).1 (SetModel.coe_mem_coe.1 hz))
    · exact fun hz => SetModel.coe_mem_coe.2 ((h ⟨z, hT _ y.2 z hz⟩).2 (SetModel.coe_mem_coe.1 hz))
  · exact ⟨⟨_, upair_mem_Vs hl x.2 y.2⟩, fun z => (hext (fun z => mem_upair) z).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)⟩
  · refine ⟨⟨_, sUnion_mem_Vs hl x.2⟩, fun z => (hext (fun z => mem_sUnion) z).trans ?_⟩
    exact ⟨fun ⟨y, hy, hz⟩ => ⟨⟨y, hT _ x.2 y hy⟩, SetModel.coe_mem_coe.1 hy, SetModel.coe_mem_coe.1 hz⟩,
      fun ⟨y, hy, hz⟩ => ⟨y, SetModel.coe_mem_coe.2 hy, SetModel.coe_mem_coe.2 hz⟩⟩
  · refine ⟨⟨_, power_mem_Vs hl x.2⟩, fun y => (hext (fun z => mem_power) y).trans ?_⟩
    exact ⟨fun h z hz => SetModel.coe_mem_coe.1 (h z (SetModel.coe_mem_coe.2 hz)),
      fun h z hz => SetModel.coe_mem_coe.2 (h ⟨z, hT _ y.2 z hz⟩ (SetModel.coe_mem_coe.1 hz))⟩
  · refine ⟨⟨_, ord_mem_Vs hl hω⟩, ⟨⟨∅, ord_mem_Vs hl (empty_mem_lim hl)⟩, SetModel.coe_mem_coe.1 empty_mem_omega,
      fun z hz => notMem_empty _ (SetModel.coe_mem_coe.2 hz)⟩, fun x hx => ?_⟩
    have hx' : succ (x : V) ∈ (omega : V) := succ_mem_omega (SetModel.coe_mem_coe.2 hx)
    exact ⟨⟨_, hT _ (ord_mem_Vs hl hω) _ hx'⟩, SetModel.coe_mem_coe.1 hx',
      fun z => (hext (fun z => mem_succ) z).trans (or_congr SetModel.coe_mem_coe Subtype.ext_iff.symm)⟩
  · obtain ⟨y, hy⟩ := h
    obtain ⟨z, hz, h⟩ := IsZ.foundation (x : V) ⟨y, SetModel.coe_mem_coe.2 hy⟩
    exact ⟨⟨z, hT _ x.2 z hz⟩, SetModel.coe_mem_coe.1 hz, fun w hw hw' =>
      h w (SetModel.coe_mem_coe.2 hw) (SetModel.coe_mem_coe.2 hw')⟩
  · obtain ⟨n, φ, d, hφ⟩ := hP.exists_formula
    have h1 : ∀ x : setSub (Vs l), P x ↔ RIn (Vs l) φ (Fin.append (fun i => (d i : V)) fun _ => (x : V)) := fun x => by
      rw [hφ fun _ => x, ← rIn_iff]
      refine iff_of_eq (congrArg _ (funext fun i => ?_))
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    have h2 : DP fun c : Fin 1 → V => RIn (Vs l) φ (Fin.append (fun i => (d i : V)) fun _ => c 0) := by
      refine (DP.rIn φ (.const (Vs l)) (v := fun i c => (Fin.append (fun i => (d i : V)) (fun _ => c 0) : Fin (n + 1) → V) i)
        fun i => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa using DT.const (d i : V)
      · simpa using DT.var 0
    have h3 : ∀ z, z ∈ sep (a : V) (fun x => RIn (Vs l) φ (Fin.append (fun i => (d i : V)) fun _ => x)) ↔
      z ∈ (a : V) ∧ RIn (Vs l) φ (Fin.append (fun i => (d i : V)) fun _ => z) := fun z => mem_sep h2
    exact ⟨⟨_, hsub (fun z hz => ((h3 z).1 hz).1) a.2⟩, fun x => (hext h3 x).trans (and_congr SetModel.coe_mem_coe (h1 x).symm)⟩
  · obtain ⟨α, hα, hx⟩ := mem_Vs'.1 x.2
    have h1 := hl.2.2 _ hα
    have h2 : (x : V) ∈ Vs (succ α) := by rw [Vs_succ (hl.1.mem hα)]; exact mem_power.2 hx
    refine ⟨⟨_, Vs_mem_Vs hl h1⟩, SetModel.coe_mem_coe.1 h2, fun y hy z hz => SetModel.coe_mem_coe.1
      (isTrans_Vs (hl.1.mem h1) y (SetModel.coe_mem_coe.2 hy) z (SetModel.coe_mem_coe.2 hz))⟩

end Embeddings

end SetModel
