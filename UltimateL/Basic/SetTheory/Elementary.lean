module

public import Mathlib.ModelTheory.ElementaryMaps
public import UltimateL.Basic.SetTheory.Ordinals

/-!
# Notions defined by the same formula in two models

`DP2 P P'` says that one formula without parameters defines the predicate `P` over `V` and the
predicate `P'` over `W`, and `DT2 f f'` says the same for functions. The tactic `prove_same` proves
this for a notion of set theory written in the same way over both models. An elementary map
from `V` to `W` then preserves the notion: `DP2.map` and `DT2.map`.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} {W : Type v} [L.Structure V] [L.Structure W] {n : ℕ}

/-- One formula without parameters defines `P` over `V` and `P'` over `W`. -/
def DP2 (P : (Fin n → V) → Prop) (P' : (Fin n → W) → Prop) : Prop :=
  ∃ φ : L.BoundedFormula Empty n, (∀ c, P c ↔ φ.Realize Empty.elim c) ∧
    ∀ c, P' c ↔ φ.Realize Empty.elim c

/-- One formula without parameters defines the graphs of `f` over `V` and of `f'` over `W`. -/
def DT2 (f : (Fin n → V) → V) (f' : (Fin n → W) → W) : Prop :=
  DP2 (fun c : Fin (n + 1) → V => c (Fin.last n) = f (Fin.init c))
    fun c : Fin (n + 1) → W => c (Fin.last n) = f' (Fin.init c)

namespace DP2

variable {P Q : (Fin n → V) → Prop} {P' Q' : (Fin n → W) → Prop}

theorem congr (h : DP2 P P') (h1 : ∀ c, Q c ↔ P c) (h2 : ∀ c, Q' c ↔ P' c) : DP2 Q Q' :=
  let ⟨φ, h3, h4⟩ := h; ⟨φ, fun c => (h1 c).trans (h3 c), fun c => (h2 c).trans (h4 c)⟩

theorem dp (h : DP2 P P') : DP P := let ⟨φ, h, _⟩ := h; (DP.of_formula φ).congr h

theorem dp' (h : DP2 P P') : DP P' := let ⟨φ, _, h⟩ := h; (DP.of_formula φ).congr h

theorem false : DP2 (fun _ : Fin n → V => False) fun _ : Fin n → W => False :=
  ⟨⊥, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem imp (h : DP2 P P') (h' : DP2 Q Q') : DP2 (fun c => P c → Q c) fun c => P' c → Q' c := by
  obtain ⟨φ, h1, h2⟩ := h
  obtain ⟨ψ, h3, h4⟩ := h'
  exact ⟨φ ⟹ ψ, fun c => (imp_congr (h1 c) (h3 c)).trans BoundedFormula.realize_imp.symm,
    fun c => (imp_congr (h2 c) (h4 c)).trans BoundedFormula.realize_imp.symm⟩

theorem not (h : DP2 P P') : DP2 (fun c => ¬ P c) fun c => ¬ P' c := h.imp false

theorem true : DP2 (fun _ : Fin n → V => True) fun _ : Fin n → W => True :=
  (false (V := V) (W := W) (n := n)).not.congr (fun _ => by simp) fun _ => by simp

theorem and (h : DP2 P P') (h' : DP2 Q Q') : DP2 (fun c => P c ∧ Q c) fun c => P' c ∧ Q' c :=
  (h.imp h'.not).not.congr (fun _ => by tauto) fun _ => by tauto

theorem or (h : DP2 P P') (h' : DP2 Q Q') : DP2 (fun c => P c ∨ Q c) fun c => P' c ∨ Q' c :=
  (h.not.imp h').congr (fun _ => by tauto) fun _ => by tauto

theorem iff (h : DP2 P P') (h' : DP2 Q Q') : DP2 (fun c => P c ↔ Q c) fun c => P' c ↔ Q' c :=
  ((h.imp h').and (h'.imp h)).congr (fun _ => by tauto) fun _ => by tauto

theorem rename {m : ℕ} (h : DP2 P P') (g : Fin n → Fin m) :
    DP2 (fun c : Fin m → V => P (c ∘ g)) fun c : Fin m → W => P' (c ∘ g) := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨renameF g φ, fun c => (h1 _).trans (realize_renameF ..).symm,
    fun c => (h2 _).trans (realize_renameF ..).symm⟩

theorem init (h : DP2 P P') : DP2 (fun c : Fin (n + 1) → V => P (Fin.init c))
    fun c : Fin (n + 1) → W => P' (Fin.init c) := h.rename Fin.castSucc

theorem all {P : (Fin n → V) → V → Prop} {P' : (Fin n → W) → W → Prop}
    (h : DP2 (fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => P' (Fin.init c) (c (Fin.last n))) :
    DP2 (fun c => ∀ x, P c x) fun c => ∀ x, P' c x := by
  obtain ⟨φ, h1, h2⟩ := h
  refine ⟨∀' φ, fun c => ?_, fun c => ?_⟩
  · rw [BoundedFormula.realize_all]
    exact forall_congr' fun x => by rw [← h1]; simp
  · rw [BoundedFormula.realize_all]
    exact forall_congr' fun x => by rw [← h2]; simp

theorem ex {P : (Fin n → V) → V → Prop} {P' : (Fin n → W) → W → Prop}
    (h : DP2 (fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => P' (Fin.init c) (c (Fin.last n))) :
    DP2 (fun c => ∃ x, P c x) fun c => ∃ x, P' c x :=
  (DP2.all (P := fun c x => ¬ P c x) (P' := fun c x => ¬ P' c x) h.not).not.congr
    (fun _ => by simp) fun _ => by simp

theorem var_eq (i j : Fin n) : DP2 (fun c : Fin n → V => c i = c j) fun c : Fin n → W => c i = c j :=
  ⟨(Term.var (Sum.inr i)) =' (Term.var (Sum.inr j)), fun _ => Iff.rfl, fun _ => Iff.rfl⟩

theorem var_mem (i j : Fin n) : DP2 (fun c : Fin n → V => c i ∈ c j) fun c : Fin n → W => c i ∈ c j :=
  ⟨(Term.var (Sum.inr i)) ∈' (Term.var (Sum.inr j)), fun c => by simp, fun c => by simp⟩

/-- Substitution of a definable function for the last variable. -/
theorem inst {P : (Fin n → V) → V → Prop} {P' : (Fin n → W) → W → Prop} {f : (Fin n → V) → V}
    {f' : (Fin n → W) → W} (hf : DT2 f f')
    (h : DP2 (fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => P' (Fin.init c) (c (Fin.last n))) :
    DP2 (fun c => P c (f c)) fun c => P' c (f' c) :=
  (DP2.ex (P := fun c x => x = f c ∧ P c x) (P' := fun c x => x = f' c ∧ P' c x) (hf.and h)).congr
    (fun _ => by simp) fun _ => by simp

/-- An elementary map preserves the formulas without parameters. -/
theorem _root_.SetModel.realize_emb (e : V ↪ₑ[L] W) (φ : L.BoundedFormula Empty n) (c : Fin n → V) :
    φ.Realize Empty.elim (fun i => e (c i)) ↔ φ.Realize Empty.elim c := by
  rw [← e.map_boundedFormula φ Empty.elim c]
  exact iff_of_eq (congrArg (fun z => φ.Realize z _) (funext fun x => x.elim))

/-- An elementary map preserves a notion defined by the same formula. -/
theorem map (h : DP2 P P') (e : V ↪ₑ[L] W) (c : Fin n → V) : P' (fun i => e (c i)) ↔ P c := by
  obtain ⟨φ, h1, h2⟩ := h
  rw [h1, h2, ← e.map_boundedFormula φ Empty.elim c]
  exact iff_of_eq (congrArg₂ _ (Subsingleton.elim _ _) rfl)

end DP2

namespace DT2

variable {f g : (Fin n → V) → V} {f' g' : (Fin n → W) → W}

theorem var (i : Fin n) : DT2 (fun c : Fin n → V => c i) fun c : Fin n → W => c i :=
  DP2.var_eq (Fin.last n) i.castSucc

theorem comp_init (h : DT2 f f') : DT2 (fun c : Fin (n + 1) → V => f (Fin.init c))
    fun c : Fin (n + 1) → W => f' (Fin.init c) := by
  refine (h.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1)))).congr
    (fun c => ?_) fun c => ?_ <;>
  · rw [show Fin.init (c ∘ Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1))) =
      Fin.init (Fin.init c) by ext i; simp [Fin.init] ]
    simp

theorem congr {k : (Fin n → V) → V} {k' : (Fin n → W) → W} (h : DT2 f f') (h1 : ∀ c, k c = f c)
    (h2 : ∀ c, k' c = f' c) : DT2 k k' :=
  DP2.congr h (fun c => by rw [h1]) fun c => by rw [h2]

theorem dt (h : DT2 f f') : DT f := DT.of_graph (DP2.dp h)

theorem dt' (h : DT2 f f') : DT f' := DT.of_graph (DP2.dp' h)

theorem map (h : DT2 f f') (e : V ↪ₑ[L] W) (c : Fin n → V) : f' (fun i => e (c i)) = e (f c) := by
  have := (DP2.map h e (Fin.snoc c (f c))).2 (by simp)
  simpa [Fin.init_def] using this.symm

end DT2

namespace DP2

variable {f g : (Fin n → V) → V} {f' g' : (Fin n → W) → W}

theorem eq (hf : DT2 f f') (hg : DT2 g g') : DP2 (fun c => f c = g c) fun c => f' c = g' c :=
  DP2.inst (P := fun c x => x = g c) (P' := fun c x => x = g' c) hf hg

theorem ne (hf : DT2 f f') (hg : DT2 g g') : DP2 (fun c => f c ≠ g c) fun c => f' c ≠ g' c :=
  (eq hf hg).not

@[defn2] theorem mem (hf : DT2 f f') (hg : DT2 g g') :
    DP2 (fun c => f c ∈ g c) fun c => f' c ∈ g' c :=
  DP2.inst (P := fun c x => x ∈ g c) (P' := fun c x => x ∈ g' c) hf
    (DP2.inst (P := fun c x => c (Fin.last n) ∈ x) (P' := fun c x => c (Fin.last n) ∈ x) hg.comp_init
      (var_mem (Fin.last n).castSucc (Fin.last (n + 1))))

@[defn2] theorem subset (hf : DT2 f f') (hg : DT2 g g') :
    DP2 (fun c => f c ⊆ g c) fun c => f' c ⊆ g' c :=
  (by prove_same : DP2 (fun c => ∀ z, z ∈ f c → z ∈ g c) fun c => ∀ z, z ∈ f' c → z ∈ g' c).congr
    (fun _ => Iff.rfl) fun _ => Iff.rfl

end DP2

/-! ### Operations -/

section

variable {f g : (Fin n → V) → V} {f' g' : (Fin n → W) → W}

@[defn2] protected theorem DT2.ite {P : (Fin n → V) → Prop} {P' : (Fin n → W) → Prop}
    [∀ c, Decidable (P c)] [∀ c, Decidable (P' c)] (hP : DP2 P P') (hf : DT2 f f') (hg : DT2 g g') :
    DT2 (fun c => if P c then f c else g c) fun c => if P' c then f' c else g' c := by
  refine DP2.congr ((hP.init.and hf).or (hP.init.not.and hg)) (fun c => ?_) fun c => ?_
  · by_cases h : P (Fin.init c) <;> simp [h]
  · by_cases h : P' (Fin.init c) <;> simp [h]

/-- Substitution in a function of parameters and one more variable. -/
theorem DT2.closed₁ {F : (Fin n → V) → V → V} {F' : (Fin n → W) → W → W}
    (hF : DT2 (fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => F' (Fin.init c) (c (Fin.last n))) {m : ℕ} (r : Fin n → Fin m)
    {g : (Fin m → V) → V} {g' : (Fin m → W) → W} (hg : DT2 g g') :
    DT2 (fun c => F (fun i => c (r i)) (g c)) fun c => F' (fun i => c (r i)) (g' c) := by
  refine DP2.inst (P := fun c x => c (Fin.last m) = F (fun i => c (r i).castSucc) x)
    (P' := fun c x => c (Fin.last m) = F' (fun i => c (r i).castSucc) x) hg.comp_init ?_
  refine (DP2.rename hF (Fin.snoc (Fin.snoc (fun i => (r i).castSucc.castSucc) (Fin.last (m + 1)) :
    Fin (n + 1) → Fin (m + 2)) (Fin.last m).castSucc)).congr (fun c => ?_) fun c => ?_ <;>
  · simp [Fin.init_def]

/-- Substitution in a function of parameters and two more variables. -/
theorem DT2.closed₂ {F : (Fin n → V) → V → V → V} {F' : (Fin n → W) → W → W → W}
    (hF : DT2 (fun c : Fin (n + 2) → V =>
        F (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
      fun c : Fin (n + 2) → W =>
        F' (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) {m : ℕ}
    (r : Fin n → Fin m) {g h : (Fin m → V) → V} {g' h' : (Fin m → W) → W} (hg : DT2 g g')
    (hh : DT2 h h') :
    DT2 (fun c => F (fun i => c (r i)) (g c) (h c)) fun c => F' (fun i => c (r i)) (g' c) (h' c) := by
  refine DP2.inst (P := fun c x => c (Fin.last m) = F (fun i => c (r i).castSucc) x (h (Fin.init c)))
    (P' := fun c x => c (Fin.last m) = F' (fun i => c (r i).castSucc) x (h' (Fin.init c)))
      hg.comp_init ?_
  refine DP2.inst (P := fun c x => c (Fin.last m).castSucc =
      F (fun i => c (r i).castSucc.castSucc) (c (Fin.last (m + 1))) x)
    (P' := fun c x => c (Fin.last m).castSucc =
      F' (fun i => c (r i).castSucc.castSucc) (c (Fin.last (m + 1))) x)
      hh.comp_init.comp_init ?_
  refine (DP2.rename hF (Fin.snoc (Fin.snoc (Fin.snoc (fun i => (r i).castSucc.castSucc.castSucc)
    (Fin.last (m + 1)).castSucc : Fin (n + 1) → Fin (m + 3)) (Fin.last (m + 2)) :
      Fin (n + 2) → Fin (m + 3)) (Fin.last m).castSucc.castSucc)).congr (fun c => ?_) fun c => ?_ <;>
  · simp [Fin.init_def]

end

section Z

variable [IsZ V] [IsZ W] {f g : (Fin n → V) → V} {f' g' : (Fin n → W) → W}

/-- Functions are defined by the same formula when membership in their values is. -/
theorem DT2.of_mem (h : DP2 (fun c : Fin (n + 1) → V => c (Fin.last n) ∈ f (Fin.init c))
    fun c : Fin (n + 1) → W => c (Fin.last n) ∈ f' (Fin.init c)) : DT2 f f' := by
  refine (DP2.all (P := fun c z => z ∈ c (Fin.last n) ↔ z ∈ f (Fin.init c))
    (P' := fun c z => z ∈ c (Fin.last n) ↔ z ∈ f' (Fin.init c)) ?_).congr
      (fun c => ⟨fun h z => by rw [h], ext⟩) fun c => ⟨fun h z => by rw [h], ext⟩
  refine DP2.iff (by prove_same) ((h.rename (Fin.snoc (fun i => i.castSucc.castSucc)
    (Fin.last (n + 1)))).congr (fun c => ?_) fun c => ?_) <;>
  · rw [show Fin.init (c ∘ Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1))) =
      Fin.init (Fin.init c) by ext i; simp [Fin.init] ]
    simp

@[defn2] theorem DT2.empty : DT2 (fun _ : Fin n → V => (∅ : V)) fun _ : Fin n → W => (∅ : W) :=
  .of_mem (DP2.false.congr (fun _ => by simp) fun _ => by simp)

@[defn2] protected theorem DT2.upair (hf : DT2 f f') (hg : DT2 g g') :
    DT2 (fun c => upair (f c) (g c)) fun c => upair (f' c) (g' c) :=
  .of_mem (DP2.congr (P := fun c => c (Fin.last n) = f (Fin.init c) ∨ c (Fin.last n) = g (Fin.init c))
    (P' := fun c => c (Fin.last n) = f' (Fin.init c) ∨ c (Fin.last n) = g' (Fin.init c))
      (by prove_same) (fun _ => mem_upair) fun _ => mem_upair)

@[defn2] protected theorem DT2.sUnion (hf : DT2 f f') :
    DT2 (fun c => sUnion (f c)) fun c => sUnion (f' c) :=
  .of_mem (DP2.congr (P := fun c => ∃ y, y ∈ f (Fin.init c) ∧ c (Fin.last n) ∈ y)
    (P' := fun c => ∃ y, y ∈ f' (Fin.init c) ∧ c (Fin.last n) ∈ y)
      (by prove_same) (fun _ => mem_sUnion) fun _ => mem_sUnion)

@[defn2] protected theorem DT2.power (hf : DT2 f f') :
    DT2 (fun c => power (f c)) fun c => power (f' c) :=
  .of_mem (DP2.congr (P := fun c => c (Fin.last n) ⊆ f (Fin.init c))
    (P' := fun c => c (Fin.last n) ⊆ f' (Fin.init c))
      (by prove_same) (fun _ => mem_power) fun _ => mem_power)

@[defn2] protected theorem DT2.union (hf : DT2 f f') (hg : DT2 g g') :
    DT2 (fun c => f c ∪ g c) fun c => f' c ∪ g' c :=
  .of_mem (DP2.congr (P := fun c => c (Fin.last n) ∈ f (Fin.init c) ∨ c (Fin.last n) ∈ g (Fin.init c))
    (P' := fun c => c (Fin.last n) ∈ f' (Fin.init c) ∨ c (Fin.last n) ∈ g' (Fin.init c))
      (by prove_same) (fun _ => mem_union) fun _ => mem_union)

@[defn2] protected theorem DT2.inter (hf : DT2 f f') (hg : DT2 g g') :
    DT2 (fun c => f c ∩ g c) fun c => f' c ∩ g' c :=
  .of_mem (DP2.congr (P := fun c => c (Fin.last n) ∈ f (Fin.init c) ∧ c (Fin.last n) ∈ g (Fin.init c))
    (P' := fun c => c (Fin.last n) ∈ f' (Fin.init c) ∧ c (Fin.last n) ∈ g' (Fin.init c))
      (by prove_same) (fun _ => mem_inter) fun _ => mem_inter)

@[defn2] protected theorem DT2.sdiff (hf : DT2 f f') (hg : DT2 g g') :
    DT2 (fun c => f c \ g c) fun c => f' c \ g' c :=
  .of_mem (DP2.congr (P := fun c => c (Fin.last n) ∈ f (Fin.init c) ∧ c (Fin.last n) ∉ g (Fin.init c))
    (P' := fun c => c (Fin.last n) ∈ f' (Fin.init c) ∧ c (Fin.last n) ∉ g' (Fin.init c))
      (by prove_same) (fun _ => mem_sdiff) fun _ => mem_sdiff)

@[defn2] protected theorem DT2.sep {P : (Fin n → V) → V → Prop} {P' : (Fin n → W) → W → Prop}
    (hf : DT2 f f') (hP : DP2 (fun c : Fin (n + 1) → V => P (Fin.init c) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => P' (Fin.init c) (c (Fin.last n))) :
    DT2 (fun c => sep (f c) (P c)) fun c => sep (f' c) (P' c) :=
  .of_mem (((DP2.mem (DT2.var _) hf.comp_init).and hP).congr (fun _ => mem_sep (hP.dp.fix _))
    fun _ => mem_sep (hP.dp'.fix _))

@[defn2] protected theorem DT2.omega : DT2 (fun _ : Fin n → V => (omega : V))
    fun _ : Fin n → W => (omega : W) :=
  .of_mem (DP2.congr (P := fun c => ∀ w, IsInductive w → c (Fin.last n) ∈ w)
    (P' := fun c => ∀ w, IsInductive w → c (Fin.last n) ∈ w)
      (by prove_same) (fun _ => mem_omega) fun _ => mem_omega)

end Z

section ZFC

variable [IsZFC V] [IsZFC W] {f g : (Fin n → V) → V} {f' g' : (Fin n → W) → W}

@[defn2] protected theorem DT2.repl {F : (Fin n → V) → V → V} {F' : (Fin n → W) → W → W}
    (hf : DT2 f f') (hF : DT2 (fun c : Fin (n + 1) → V => F (Fin.init c) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => F' (Fin.init c) (c (Fin.last n))) :
    DT2 (fun c => repl (f c) (F c)) fun c => repl (f' c) (F' c) := by
  have h := DT2.closed₁ hF (fun i => i.castSucc.castSucc) (DT2.var (V := V) (W := W) (Fin.last (n + 1)))
  refine .of_mem (DP2.congr (DP2.ex (P := fun c y => y ∈ f (Fin.init c) ∧ c (Fin.last n) = F (Fin.init c) y)
    (P' := fun c y => y ∈ f' (Fin.init c) ∧ c (Fin.last n) = F' (Fin.init c) y)
      ((by prove_same : DP2 _ _).and (DP2.eq (by prove_same) h)))
        (fun c => mem_repl (hF.dt.closed₁ (fun _ => .const _) (.var 0)))
          fun c => mem_repl (hF.dt'.closed₁ (fun _ => .const _) (.var 0)))

@[defn2] protected theorem DT2.recV {H : (Fin n → V) → V → V → V} {H' : (Fin n → W) → W → W → W}
    (hH : DT2 (fun c : Fin (n + 2) → V =>
        H (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
      fun c : Fin (n + 2) → W =>
        H' (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    (hf : DT2 f f') : DT2 (fun c => recV (H c) (f c)) fun c => recV (H' c) (f' c) := by
  have h : DP2 (fun c : Fin (n + 1) → V => RecRel (H (Fin.init c)) (f (Fin.init c)) (c (Fin.last n)))
      fun c : Fin (n + 1) → W => RecRel (H' (Fin.init c)) (f' (Fin.init c)) (c (Fin.last n)) := by
    unfold RecRel IsAttempt
    refine DP2.ex (DP2.and (DP2.all (DP2.all (DP2.imp (by prove_same) (DP2.ex
      (DP2.and (by prove_same) (DP2.and (by prove_same) (DP2.eq (by prove_same) ?_))))))) (by prove_same))
    exact DT2.closed₂ hH (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc) (by prove_same)
      (by prove_same)
  exact h.congr
    (fun c => (recRel_iff (hH.dt.closed₂ (t := fun i _ => Fin.init c i) (fun _ => .const _) (.var 0)
      (.var 1))).symm)
    fun c => (recRel_iff (hH.dt'.closed₂ (t := fun i _ => Fin.init c i) (fun _ => .const _) (.var 0)
      (.var 1))).symm

end ZFC

/-! ### Notions with one, two or three arguments -/

namespace Emb

variable {V W : Type*} [L.Structure V] [L.Structure W] (e : V ↪ₑ[L] W)

theorem iff₁ {P : V → Prop} {P' : W → Prop} (h : DP2 (fun c : Fin 1 → V => P (c 0)) fun c : Fin 1 → W => P' (c 0))
    (x : V) : P' (e x) ↔ P x := h.map e ![x]

theorem iff₂ {P : V → V → Prop} {P' : W → W → Prop}
    (h : DP2 (fun c : Fin 2 → V => P (c 0) (c 1)) fun c : Fin 2 → W => P' (c 0) (c 1)) (x y : V) :
    P' (e x) (e y) ↔ P x y := h.map e ![x, y]

theorem iff₃ {P : V → V → V → Prop} {P' : W → W → W → Prop}
    (h : DP2 (fun c : Fin 3 → V => P (c 0) (c 1) (c 2)) fun c : Fin 3 → W => P' (c 0) (c 1) (c 2)) (x y z : V) :
    P' (e x) (e y) (e z) ↔ P x y z := h.map e ![x, y, z]

theorem eq₁ {F : V → V} {F' : W → W} (h : DT2 (fun c : Fin 1 → V => F (c 0)) fun c : Fin 1 → W => F' (c 0)) (x : V) :
    e (F x) = F' (e x) := (h.map e ![x]).symm

theorem eq₂ {F : V → V → V} {F' : W → W → W}
    (h : DT2 (fun c : Fin 2 → V => F (c 0) (c 1)) fun c : Fin 2 → W => F' (c 0) (c 1)) (x y : V) :
    e (F x y) = F' (e x) (e y) := (h.map e ![x, y]).symm

end Emb

end SetModel
