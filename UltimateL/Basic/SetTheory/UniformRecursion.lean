module

public import UltimateL.Basic.SetTheory.Uniform

/-!
# Replacement and recursion by one formula in all models

The calculus of `UltimateL.Basic.SetTheory.Uniform` for the operations `repl` and `recV`: when one formula defines the
function that is iterated, one formula defines the operation in all models of ZFC.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {n : ℕ}

/-- The function is definable in each model. -/
theorem UT.dt {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (h : UT f) (A : ZModel.{u}) : DT (f A) := DT.of_graph (UP.dp h A)

/-- Substitution in a function of parameters and one more variable. -/
theorem UT.closed₁ {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A}
    (hF : UT fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) {m : ℕ} (r : Fin n → Fin m)
    {g : ∀ A : ZModel.{u}, (Fin m → A) → A} (hg : UT g) : UT fun A c => F A (fun i => c (r i)) (g A c) := by
  refine UP.inst (P := fun A c x => c (Fin.last m) = F A (fun i => c (r i).castSucc) x) hg.comp_init ?_
  refine (UP.rename hF (Fin.snoc (Fin.snoc (fun i => (r i).castSucc.castSucc) (Fin.last (m + 1)) :
    Fin (n + 1) → Fin (m + 2)) (Fin.last m).castSucc)).congr fun A c => ?_
  simp [Fin.init_def]

/-- Substitution in a function of parameters and two more variables. -/
theorem UT.closed₂ {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A}
    (hF : UT fun A (c : Fin (n + 2) → A) => F A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    {m : ℕ} (r : Fin n → Fin m) {g h : ∀ A : ZModel.{u}, (Fin m → A) → A} (hg : UT g) (hh : UT h) :
    UT fun A c => F A (fun i => c (r i)) (g A c) (h A c) := by
  refine UP.inst (P := fun A c x => c (Fin.last m) = F A (fun i => c (r i).castSucc) x (h A (Fin.init c)))
    hg.comp_init ?_
  refine UP.inst (P := fun A c x => c (Fin.last m).castSucc =
      F A (fun i => c (r i).castSucc.castSucc) (c (Fin.last (m + 1))) x) hh.comp_init.comp_init ?_
  refine (UP.rename hF (Fin.snoc (Fin.snoc (Fin.snoc (fun i => (r i).castSucc.castSucc.castSucc)
    (Fin.last (m + 1)).castSucc : Fin (n + 1) → Fin (m + 3)) (Fin.last (m + 2)) :
      Fin (n + 2) → Fin (m + 3)) (Fin.last m).castSucc.castSucc)).congr fun A c => ?_
  simp [Fin.init_def]

@[defnu] protected theorem UT.repl {f : ∀ A : ZModel.{u}, (Fin n → A) → A} {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A}
    (hf : UT f) (hF : UT fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) :
    UT fun A c => SetModel.repl (f A c) (F A c) := by
  have h := UT.closed₁ hF (fun i => i.castSucc.castSucc) (UT.var (Fin.last (n + 1)))
  refine .of_mem ((UP.ex (P := fun A c y => y ∈ f A (Fin.init c) ∧ c (Fin.last n) = F A (Fin.init c) y)
    ((UP.mem (.var _) hf.comp_init.comp_init).and (UP.eq (UT.var (Fin.last n).castSucc) h))).congr
      fun A c => mem_repl ((hF.dt A).closed₁ (t := fun i _ => Fin.init c i) (fun _ => .const _) (.var 0)))

@[defnu] protected theorem UT.recV {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} {f : ∀ A : ZModel.{u}, (Fin n → A) → A}
    (hH : UT fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1))))
    (hf : UT f) : UT fun A c => SetModel.recV (H A c) (f A c) := by
  have h : UP fun A (c : Fin (n + 1) → A) => RecRel (H A (Fin.init c)) (f A (Fin.init c)) (c (Fin.last n)) := by
    unfold RecRel IsAttempt
    refine UP.ex (UP.and (UP.all (UP.all (UP.imp (by prove_up) (UP.ex
      (UP.and (by prove_up) (UP.and (by prove_up) (UP.eq (by prove_up) ?_))))))) (by prove_up))
    exact UT.closed₂ hH (fun i => i.castSucc.castSucc.castSucc.castSucc.castSucc) (by prove_up) (by prove_up)
  exact h.congr fun A c => (recRel_iff ((hH.dt A).closed₂ (t := fun i _ => Fin.init c i) (fun _ => .const _) (.var 0)
    (.var 1))).symm

end SetModel
