module

public import UltimateL.Basic.Forcing.Closed
public import UltimateL.Basic.SetTheory.Reflection

/-!
# The forcing relation in two models

For a fixed formula, the forcing relation and the box modality are defined by the same formula in all models
(`DP2.forces`, `DP2.box`), so they are preserved by elementary embeddings.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] {W : Type v} [L.Structure W]

variable [IsZT V] [IsZT W]

theorem DP2.FEq {m : ℕ} {f g h k l : (Fin m → V) → V} {f' g' h' k' l' : (Fin m → W) → W} (hf : DT2 f f')
    (hg : DT2 g g') (hh : DT2 h h') (hk : DT2 k k') (hl : DT2 l l') :
    DP2 (fun c => SetModel.FEq (f c) (g c) (h c) (k c) (l c))
      fun c => SetModel.FEq (f' c) (g' c) (h' c) (k' c) (l' c) := by
  unfold SetModel.FEq Bisim Match NE Le nm chk opair succ; prove_same

theorem DP2.FMem {m : ℕ} {f g h k l : (Fin m → V) → V} {f' g' h' k' l' : (Fin m → W) → W} (hf : DT2 f f')
    (hg : DT2 g g') (hh : DT2 h h') (hk : DT2 k k') (hl : DT2 l l') :
    DP2 (fun c => SetModel.FMem (f c) (g c) (h c) (k c) (l c))
      fun c => SetModel.FMem (f' c) (g' c) (h' c) (k' c) (l' c) := by
  unfold SetModel.FMem SetModel.FEq Bisim Match NE Le nm chk opair succ; prove_same

theorem DP2.forces {n : ℕ} (φ : L.BoundedFormula Empty n) : ∀ {m : ℕ} {f g h : (Fin m → V) → V}
    {f' g' h' : (Fin m → W) → W} {v : Fin n → (Fin m → V) → V} {v' : Fin n → (Fin m → W) → W},
    DT2 f f' → DT2 g g' → DT2 h h' → (∀ i, DT2 (v i) (v' i)) →
      DP2 (fun c => Forces (f c) (g c) φ (h c) fun i => v i c)
        fun c => Forces (f' c) (g' c) φ (h' c) fun i => v' i c := by
  induction φ with
  | falsum => exact fun _ _ _ _ => DP2.false
  | equal t₁ t₂ =>
    exact fun hf hg hh hv => DP2.FEq hf hg hh (DT2.tv hv t₁) (DT2.tv hv t₂)
  | rel r ts =>
    cases r
    exact fun hf hg hh hv => DP2.FMem hf hg hh (DT2.tv hv (ts 0)) (DT2.tv hv (ts 1))
  | imp φ ψ ih₁ ih₂ =>
    intro m f g h f' g' h' v v' hf hg hh hv
    have hL : DP2 (fun c : Fin (m + 1) → V => Le (f (Fin.init c)) (g (Fin.init c)) (c (Fin.last m)) (h (Fin.init c)))
        fun c : Fin (m + 1) → W => Le (f' (Fin.init c)) (g' (Fin.init c)) (c (Fin.last m)) (h' (Fin.init c)) := by
      have h1 := hf.comp_init
      have h2 := hg.comp_init
      have h3 := hh.comp_init
      unfold Le opair; prove_same
    exact (DP2.mem hh hf).and (DP2.all (hL.imp
      ((ih₁ hf.comp_init hg.comp_init (DT2.var _) fun i => (hv i).comp_init).imp
        (ih₂ hf.comp_init hg.comp_init (DT2.var _) fun i => (hv i).comp_init))))
  | @all k φ ih =>
    intro m f g h f' g' h' v v' hf hg hh hv
    refine (DP2.mem hh hf).and (DP2.all ?_)
    let w : Fin (k + 1) → (Fin (m + 1) → V) → V :=
      Fin.snoc (α := fun _ => (Fin (m + 1) → V) → V) (fun i c => v i (Fin.init c)) fun c => c (Fin.last m)
    let w' : Fin (k + 1) → (Fin (m + 1) → W) → W :=
      Fin.snoc (α := fun _ => (Fin (m + 1) → W) → W) (fun i c => v' i (Fin.init c)) fun c => c (Fin.last m)
    have hw : ∀ i, DT2 (w i) (w' i) := by
      refine Fin.lastCases ?_ fun i => ?_
      · simpa [w, w'] using DT2.var (V := V) (W := W) (Fin.last m)
      · simpa [w, w'] using (hv i).comp_init
    refine (ih hf.comp_init hg.comp_init hh.comp_init hw).congr (fun c => iff_of_eq (congrArg _ ?_)) fun c =>
      iff_of_eq (congrArg _ ?_) <;>
    · ext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [w, w']

theorem DP2.box {n : ℕ} (φ : L.BoundedFormula Empty n) {m : ℕ} {f : (Fin m → V) → V} {f' : (Fin m → W) → W}
    {a : Fin n → (Fin m → V) → V} {a' : Fin n → (Fin m → W) → W} (hf : DT2 f f') (ha : ∀ i, DT2 (a i) (a' i)) :
    DP2 (fun c => Box (f c) φ fun i => a i c) fun c => Box (f' c) φ fun i => a' i c := by
  have h1 : DP2 (fun c : Fin (m + 1 + 1) → V => IsPoset (c (Fin.last m).castSucc) (c (Fin.last (m + 1))))
      fun c : Fin (m + 1 + 1) → W => IsPoset (c (Fin.last m).castSucc) (c (Fin.last (m + 1))) := by
    unfold IsPoset Le opair; prove_same
  have h2 : DP2 (fun c : Fin (m + 1 + 1) → V => DirClosed (f (Fin.init (Fin.init c))) (c (Fin.last m).castSucc)
      (c (Fin.last (m + 1)))) fun c : Fin (m + 1 + 1) → W => DirClosed (f' (Fin.init (Fin.init c)))
        (c (Fin.last m).castSucc) (c (Fin.last (m + 1))) := by
    have h3 := hf.comp_init.comp_init
    unfold DirClosed IsDirected Le SizeLt LeC IsInj IsFunc app ran prod opair; prove_same
  have h4 : ∀ i, DT2 (fun c : Fin (m + 1 + 1 + 1) → V => chk (a i (Fin.init (Fin.init (Fin.init c)))))
      fun c : Fin (m + 1 + 1 + 1) → W => chk (a' i (Fin.init (Fin.init (Fin.init c)))) := fun i => by
    have := (ha i).comp_init.comp_init.comp_init
    unfold chk opair; prove_same
  exact DP2.all (DP2.all (h1.imp (h2.imp (DP2.all ((DP2.mem (DT2.var _) (DT2.var _)).imp
    (DP2.forces φ (DT2.var _) (DT2.var _) (DT2.var _) h4))))))

/-- An elementary map preserves the forcing relation. -/
theorem forces_map (e : V ↪ₑ[L] W) {n : ℕ} (φ : L.BoundedFormula Empty n) (P R p : V) (v : Fin n → V) :
    Forces (e P) (e R) φ (e p) (fun i => e (v i)) ↔ Forces P R φ p v := by
  have h := DP2.forces (V := V) (W := W) φ (m := 3 + n) (f := fun c => c (Fin.castAdd n 0))
    (g := fun c => c (Fin.castAdd n 1)) (h := fun c => c (Fin.castAdd n 2)) (f' := fun c => c (Fin.castAdd n 0))
    (g' := fun c => c (Fin.castAdd n 1)) (h' := fun c => c (Fin.castAdd n 2)) (v := fun i c => c (Fin.natAdd 3 i))
    (v' := fun i c => c (Fin.natAdd 3 i)) (.var _) (.var _) (.var _) fun i => .var _
  have h1 := h.map e (Fin.append ![P, R, p] v)
  simpa using h1

/-- An elementary map preserves the box modality. -/
theorem box_map (e : V ↪ₑ[L] W) {n : ℕ} (φ : L.BoundedFormula Empty n) (κ : V) (a : Fin n → V) :
    Box (e κ) φ (fun i => e (a i)) ↔ Box κ φ a := by
  have h := DP2.box (V := V) (W := W) φ (m := n + 1) (f := fun c => c (Fin.last n)) (f' := fun c => c (Fin.last n))
    (a := fun i c => c i.castSucc) (a' := fun i c => c i.castSucc) (.var _) fun i => .var _
  have h1 := h.map e (Fin.snoc a κ)
  simpa using h1

/-! ### Notions with one, two or three arguments -/

namespace Emb

omit [IsZT V] [IsZT W]

variable (e : V ↪ₑ[L] W)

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
