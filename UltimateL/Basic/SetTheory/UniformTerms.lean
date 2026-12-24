module

public import UltimateL.Basic.SetTheory.ConstructibleCodes
public import UltimateL.Basic.Determinacy.Cones

/-!
# Uniform definitions of further operations

The rules of `prove_up` for operations that are defined by cases, by recursion or by a least ordinal: `if … then … else`, `lst`, `bigU`,
`lam`, `natRec`, `rk`, `Vs`, the sets of functions and of finite sequences, the reals and their halves. One formula defines each of them in
all models of ZF.

A set `R` of pairs that well-orders the set `S` (`IsWellOn R S`) has a rank function `wrk R S`, the isomorphism of `(S, R)` with an ordinal
(`IsWellOn.isFunc_wrk`, `IsWellOn.wrk_mem_iff`, `IsWellOn.isOrd_ran_wrk`). It is uniformly definable as well.
-/

@[expose] public section

namespace SetModel

universe u

/-! ### Substitution -/

section Subst

variable {n m k : ℕ}

theorem UT.rename {f : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (r : Fin n → Fin m) : UT fun A (c : Fin m → A) => f A (c ∘ r) := by
  refine (UP.rename hf (Fin.snoc (fun i => (r i).castSucc) (Fin.last m))).congr fun A c => ?_
  rw [show Fin.init (c ∘ Fin.snoc (fun i => (r i).castSucc) (Fin.last m)) = Fin.init c ∘ r by ext i; simp [Fin.init] ]
  simp

private theorem UP.subst_append : ∀ {k : ℕ} {P : ∀ A : ZModel.{u}, (Fin (m + k) → A) → Prop} {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A},
    UP P → (∀ i, UT (t i)) → UP fun A (c : Fin m → A) => P A (Fin.append c fun i => t i A c)
  | 0, P, t, hP, _ => hP.congr fun A c => iff_of_eq (congrArg _ (funext fun i => by
      refine Fin.addCases (fun i => ?_) (fun i => i.elim0) i
      rw [Fin.append_left]; rfl))
  | k + 1, P, t, hP, ht => by
      have h1 : UP fun A (d : Fin (m + k) → A) => P A (Fin.snoc d (t (Fin.last k) A (d ∘ Fin.castAdd k))) :=
        UP.inst (P := fun A d x => P A (Fin.snoc d x)) ((ht (Fin.last k)).rename (Fin.castAdd k)) (hP.congr fun A c => by rw [Fin.snoc_init_self])
      refine (UP.subst_append h1 (t := fun i => t i.castSucc) fun i => ht _).congr fun A c => iff_of_eq (congrArg _ ?_)
      have h2 : (Fin.append c fun i : Fin k => t i.castSucc A c) ∘ Fin.castAdd k = c := funext fun i => Fin.append_left _ _ i
      rw [h2, ← Fin.append_snoc]
      exact congrArg _ (funext fun i => by refine Fin.lastCases ?_ (fun i => ?_) i <;> simp)

/-- Substitution of uniformly definable functions in a uniformly definable predicate. -/
theorem UP.subst {P : ∀ A : ZModel.{u}, (Fin k → A) → Prop} (hP : UP P) {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} (ht : ∀ i, UT (t i)) :
    UP fun A c => P A fun i => t i A c :=
  (UP.subst_append (hP.rename (Fin.natAdd m)) ht).congr fun A c => iff_of_eq (congrArg _ (funext fun i => (Fin.append_right c (fun i => t i A c) i).symm))

/-- Substitution of uniformly definable functions in a uniformly definable function. -/
theorem UT.subst {f : ∀ A : ZModel.{u}, (Fin k → A) → A} (hf : UT f) {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} (ht : ∀ i, UT (t i)) :
    UT fun A c => f A fun i => t i A c := by
  refine (UP.subst hf (t := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin (m + 1) → A) → A) (fun i A c => t i A (Fin.init c)) fun A c => c (Fin.last m))
    (Fin.lastCases (by simpa using UT.var _) fun i => by simpa using (ht i).comp_init)).congr fun A c => ?_
  simp [Fin.init_def]

/-- A uniformly definable predicate of parameters and one more variable, after substitution. -/
theorem UP.closed₁ {P : ∀ A : ZModel.{u}, (Fin k → A) → A → Prop} (hP : UP fun A (c : Fin (k + 1) → A) => P A (Fin.init c) (c (Fin.last k)))
    {m : ℕ} {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} {g : ∀ A : ZModel.{u}, (Fin m → A) → A} (ht : ∀ i, UT (t i)) (hg : UT g) :
    UP fun A c => P A (fun i => t i A c) (g A c) := by
  refine (hP.subst (t := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin m → A) → A) t g)
    (Fin.lastCases (by simpa using hg) fun i => by simpa using ht i)).congr fun A c => ?_
  simp [Fin.init_def]

/-- A uniformly definable function of parameters and one more variable, after substitution. -/
theorem UT.closed₁' {F : ∀ A : ZModel.{u}, (Fin k → A) → A → A} (hF : UT fun A (c : Fin (k + 1) → A) => F A (Fin.init c) (c (Fin.last k)))
    {m : ℕ} {t : Fin k → ∀ A : ZModel.{u}, (Fin m → A) → A} {g : ∀ A : ZModel.{u}, (Fin m → A) → A} (ht : ∀ i, UT (t i)) (hg : UT g) :
    UT fun A c => F A (fun i => t i A c) (g A c) := by
  have h := hF.subst (t := Fin.snoc (α := fun _ => ∀ A : ZModel.{u}, (Fin m → A) → A) t g)
    (Fin.lastCases (by simpa using hg) fun i => by simpa using ht i)
  simpa [Fin.init_def] using h

end Subst

/-! ### Rules of `prove_up` -/

section Uniform

variable {n : ℕ} {f g h : ∀ A : ZModel.{u}, (Fin n → A) → A}

@[defnu] protected theorem UT.ite {P : ∀ A : ZModel.{u}, (Fin n → A) → Prop} [∀ A c, Decidable (P A c)] (hP : UP P) (hf : UT f) (hg : UT g) :
    UT fun A c => if P A c then f A c else g A c := by
  refine ((hP.init.and (UP.eq (.var (Fin.last n)) hf.comp_init)).or
    (hP.init.not.and (UP.eq (.var (Fin.last n)) hg.comp_init))).congr fun A c => ?_
  by_cases h : P A (Fin.init c) <;> simp [h]

theorem UP.last₂ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    UP fun A (c : Fin (n + 2) → A) => P A (Fin.init (Fin.init c)) (c (Fin.last (n + 1))) := by
  refine (hP.rename (Fin.snoc (fun i => i.castSucc.castSucc) (Fin.last (n + 1)))).congr fun A c => ?_
  simp [Fin.init_def]

theorem UP.last₃ {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) :
    UP fun A (c : Fin (n + 3) → A) => P A (Fin.init (Fin.init (Fin.init c))) (c (Fin.last (n + 2))) := by
  refine (hP.rename (Fin.snoc (fun i => i.castSucc.castSucc.castSucc) (Fin.last (n + 2)))).congr fun A c => ?_
  simp [Fin.init_def]

@[defnu] protected theorem UT.lst {P : ∀ A : ZModel.{u}, (Fin n → A) → A → Prop}
    (hP : UP fun A (c : Fin (n + 1) → A) => P A (Fin.init c) (c (Fin.last n))) : UT fun A c => lst (P A c) := by
  refine UP.congr (UP.or (UP.and (by prove_up) (UP.and hP (UP.all (UP.imp (by prove_up) hP.last₂.not))))
    (UP.and (UP.all (UP.and (by prove_up) (UP.and hP.last₂ (UP.all (UP.imp (by prove_up) hP.last₃.not)))).not) (by prove_up)))
    fun A c => lst_eq_iff

@[defnu] protected theorem UT.succ (hf : UT f) : UT fun A c => succ (f A c) := by unfold SetModel.succ; prove_up

@[defnu] protected theorem UT.ran (hf : UT f) : UT fun A c => ran (f A c) := by unfold SetModel.ran; prove_up

@[defnu] protected theorem UT.prod (hf : UT f) (hg : UT g) : UT fun A c => prod (f A c) (g A c) := by unfold SetModel.prod; prove_up

@[defnu] protected theorem UT.bigU {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : UT f)
    (hF : UT fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) : UT fun A c => bigU (f A c) (F A c) :=
  (UT.repl hf hF).sUnion

@[defnu] protected theorem UT.lam {F : ∀ A : ZModel.{u}, (Fin n → A) → A → A} (hf : UT f)
    (hF : UT fun A (c : Fin (n + 1) → A) => F A (Fin.init c) (c (Fin.last n))) : UT fun A c => lam (f A c) (F A c) :=
  UT.repl (F := fun A c y => opair y (F A c y)) hf ((UT.var _).opair hF)

@[defnu] protected theorem UT.rst (hf : UT f) (hg : UT g) : UT fun A c => rst (f A c) (g A c) := by unfold SetModel.rst; prove_up

@[defnu] protected theorem UT.funcs (hf : UT f) (hg : UT g) : UT fun A c => funcs (f A c) (g A c) := by
  unfold SetModel.funcs; prove_up

@[defnu] protected theorem UT.fins (hf : UT f) : UT fun A c => fins (f A c) := by unfold SetModel.fins; prove_up

@[defnu] protected theorem UT.FinSeq (hf : UT f) : UT fun A c => FinSeq (f A c) := by unfold SetModel.FinSeq; prove_up

@[defnu] protected theorem UT.snoc (hf : UT f) (hg : UT g) : UT fun A c => snoc (f A c) (g A c) := by unfold SetModel.snoc; prove_up

@[defnu] protected theorem UT.pfst (hf : UT f) : UT fun A c => pfst (f A c) := by unfold SetModel.pfst; prove_up

@[defnu] protected theorem UT.psnd (hf : UT f) : UT fun A c => psnd (f A c) := by unfold SetModel.psnd; prove_up

@[defnu] protected theorem UT.rk (hf : UT f) : UT fun A c => rk (f A c) := by unfold SetModel.rk; prove_up

@[defnu] protected theorem UT.Vs (hf : UT f) : UT fun A c => Vs (f A c) := by unfold SetModel.Vs; prove_up

/-- A function of parameters and two more variables, at the predecessor of the last variable but one and at a value of the last one. -/
theorem UT.natStep {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A}
    (hH : UT fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) :
    UT fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (sUnion (Fin.init c (Fin.last n)))
      (app (c (Fin.last (n + 1))) (sUnion (Fin.init c (Fin.last n)))) :=
  UT.closed₂ hH (fun i => i.castSucc.castSucc) (g := fun A c => sUnion (Fin.init c (Fin.last n)))
    (h := fun A c => app (c (Fin.last (n + 1))) (sUnion (Fin.init c (Fin.last n)))) (by prove_up) (by prove_up)

open Classical in
@[defnu] protected theorem UT.natRec {a : ∀ A : ZModel.{u}, (Fin n → A) → A} {H : ∀ A : ZModel.{u}, (Fin n → A) → A → A → A} (ha : UT a)
    (hH : UT fun A (c : Fin (n + 2) → A) => H A (Fin.init (Fin.init c)) (Fin.init c (Fin.last n)) (c (Fin.last (n + 1)))) (hf : UT f) :
    UT fun A c => natRec (a A c) (H A c) (f A c) := by
  unfold SetModel.natRec
  exact UT.recV (H := fun A c n g => if n = ∅ then a A c else H A c (sUnion n) (app g (sUnion n)))
    (UT.ite (by prove_up) ha.comp_init.comp_init (UT.natStep hH)) hf

@[defnu] protected theorem UT.dbl (hf : UT f) : UT fun A c => dbl (f A c) := by unfold SetModel.dbl; prove_up

@[defnu] protected theorem UT.odi (hf : UT f) : UT fun A c => odi (f A c) := by unfold SetModel.odi; prove_up

@[defnu] protected theorem UT.Rl : UT fun A (_ : Fin n → A) => Rl A := by unfold SetModel.Rl; prove_up

@[defnu] protected theorem UT.evn (hf : UT f) : UT fun A c => evn (f A c) := by unfold SetModel.evn; prove_up

@[defnu] protected theorem UT.odd (hf : UT f) : UT fun A c => odd (f A c) := by unfold SetModel.odd; prove_up

end Uniform

/-! ### The rank function of a well-order -/

section Defs

variable {V : Type u} [L.Structure V] [IsZF V] {n : ℕ}

/-- The set `R` of pairs well-orders the set `S`; `⟨x, y⟩ ∈ R` says that `x` is before `y`. -/
def IsWellOn (R S : V) : Prop :=
  (∀ x, x ∈ S → ∀ y, y ∈ S → ∀ z, z ∈ S → opair x y ∈ R → opair y z ∈ R → opair x z ∈ R) ∧
    (∀ x, x ∈ S → ∀ y, y ∈ S → opair x y ∈ R ∨ x = y ∨ opair y x ∈ R) ∧
      ∀ B, B ⊆ S → (∃ x, x ∈ B) → ∃ x, x ∈ B ∧ ∀ y, y ∈ B → opair y x ∉ R

@[defn] protected theorem DP.isWellOn {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DP fun c => IsWellOn (f c) (g c) := by
  unfold SetModel.IsWellOn; prove_def

/-- `c` is a function on `S` that sends each element to the set of the values at the elements before it. -/
def IsRkOn (R S c : V) : Prop := IsFn c S ∧ ∀ x, x ∈ S → app c x = repl (sep S fun y => opair y x ∈ R) fun y => app c y

@[defn] protected theorem DP.isRkOn {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsRkOn (f c) (g c) (h c) := by unfold SetModel.IsRkOn; prove_def

/-- The rank function of the well-order `R` of `S`. -/
noncomputable def wrk (R S : V) : V := lam S fun x => lst fun α => ∃ c, IsRkOn R S c ∧ α = app c x

@[defn] protected theorem DT.wrk {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => wrk (f c) (g c) := by
  unfold SetModel.wrk; prove_def

variable {R S c c' x y : V}

theorem IsRkOn.mem_iff (hc : IsRkOn R S c) (hx : x ∈ S) {z : V} :
    z ∈ app c x ↔ ∃ y, y ∈ S ∧ opair y x ∈ R ∧ z = app c y := by
  rw [hc.2 x hx, mem_repl]; simp only [mem_sep (P := fun y => opair y x ∈ R), and_assoc]

namespace IsWellOn

variable (h : IsWellOn R S)

include h

theorem irrefl (hx : x ∈ S) : opair x x ∉ R := by
  obtain ⟨y, hy, h1⟩ := h.2.2 (upair x x) (fun z hz => by rw [mem_upair, or_self] at hz; exact hz ▸ hx) ⟨x, by simp⟩
  rw [mem_upair, or_self] at hy
  exact hy ▸ h1 y (by simp [hy])

/-- Induction along a well-order. -/
theorem induction {P : V → Prop} (hs : ∀ x, x ∈ S → (∀ y, y ∈ S → opair y x ∈ R → P y) → P x) (hx : x ∈ S)
    (hP : DP fun c : Fin 1 → V => P (c 0) := by prove_def) : P x := by
  by_contra hcon
  have hm : ∀ z, z ∈ sep S (fun z => ¬ P z) ↔ z ∈ S ∧ ¬ P z := fun z => mem_sep hP.not
  obtain ⟨y, hy, h1⟩ := h.2.2 _ (fun z hz => ((hm z).1 hz).1) ⟨x, (hm x).2 ⟨hx, hcon⟩⟩
  obtain ⟨hyS, hy⟩ := (hm y).1 hy
  exact hy (hs y hyS fun z hz hzy => not_not.1 fun hPz => h1 z ((hm z).2 ⟨hz, hPz⟩) hzy)

theorem exists_isRkOn : ∃ c, IsRkOn R S c := by
  obtain ⟨c, hc⟩ := exists_collapse (S := S) (R := fun x y => opair x y ∈ R) (by prove_def) h.2.2
  refine ⟨lam S fun x => app c x, isFn_lam S, fun x hx => ext fun z => ?_⟩
  rw [app_lam hx, hc x hx, mem_repl]
  refine exists_congr fun y => ?_
  rw [mem_sep, and_assoc]
  exact and_congr_right fun hy => and_congr_right fun _ => by rw [app_lam hy]

theorem isRkOn_unique (hc : IsRkOn R S c) (hc' : IsRkOn R S c') (hx : x ∈ S) : app c x = app c' x :=
  h.induction (P := fun x => app c x = app c' x) (fun x hx ih => ext fun z => by
    rw [hc.mem_iff hx, hc'.mem_iff hx]
    exact exists_congr fun y => and_congr_right fun hy => and_congr_right fun hyx => by rw [ih y hy hyx]) hx

theorem isOrd_of_isRkOn (hc : IsRkOn R S c) (hx : x ∈ S) : IsOrd (app c x) :=
  h.induction (P := fun x => IsOrd (app c x)) (fun x hx ih => ⟨fun y hy z hz => by
    obtain ⟨y, hyS, hyx, rfl⟩ := (hc.mem_iff hx).1 hy
    obtain ⟨z, hzS, hzy, rfl⟩ := (hc.mem_iff hyS).1 hz
    exact (hc.mem_iff hx).2 ⟨z, hzS, h.1 z hzS y hyS x hx hzy hyx, rfl⟩, fun y hy => by
    obtain ⟨y, hyS, hyx, rfl⟩ := (hc.mem_iff hx).1 hy
    exact (ih y hyS hyx).1⟩) hx

/-- The rank function sends each element to the set of the ranks of the elements before it. -/
theorem isRkOn_wrk : IsRkOn R S (wrk R S) := by
  obtain ⟨c, hc⟩ := h.exists_isRkOn
  have h1 : wrk R S = c := (isFn_lam S).ext hc.1 fun x hx => by
    change app (wrk R S) x = _
    rw [wrk, app_lam hx]
    obtain ⟨-, ⟨c', hc', h2⟩, -⟩ := lst_spec (P := fun α => ∃ c, IsRkOn R S c ∧ α = app c x) (h.isOrd_of_isRkOn hc hx) ⟨c, hc, rfl⟩
    rw [h2]; exact h.isRkOn_unique hc' hc hx
  rwa [h1]

theorem eq_wrk (hc : IsRkOn R S c) : c = wrk R S := hc.1.ext h.isRkOn_wrk.1 fun _ hx => h.isRkOn_unique hc h.isRkOn_wrk hx

theorem isFunc_wrk : IsFunc (wrk R S) S (ran (wrk R S)) := h.isRkOn_wrk.1

theorem isOrd_wrk (hx : x ∈ S) : IsOrd (app (wrk R S) x) := h.isOrd_of_isRkOn h.isRkOn_wrk hx

/-- The rank function preserves and reflects the order. -/
theorem wrk_mem_iff (hx : x ∈ S) (hy : y ∈ S) : app (wrk R S) x ∈ app (wrk R S) y ↔ opair x y ∈ R := by
  have h1 : ∀ {x y}, x ∈ S → y ∈ S → opair x y ∈ R → app (wrk R S) x ∈ app (wrk R S) y := fun hx hy hxy =>
    (h.isRkOn_wrk.mem_iff hy).2 ⟨_, hx, hxy, rfl⟩
  refine ⟨fun h2 => ?_, h1 hx hy⟩
  rcases h.2.1 x hx y hy with h3 | rfl | h3
  · exact h3
  · exact (mem_irrefl _ h2).elim
  · exact (mem_asymm h2 (h1 hy hx h3)).elim

theorem wrk_inj (hx : x ∈ S) (hy : y ∈ S) (he : app (wrk R S) x = app (wrk R S) y) : x = y := by
  rcases h.2.1 x hx y hy with h3 | h3 | h3
  · exact (mem_irrefl _ (he ▸ (h.wrk_mem_iff hx hy).2 h3)).elim
  · exact h3
  · exact (mem_irrefl _ (he ▸ (h.wrk_mem_iff hy hx).2 h3)).elim

/-- The order type: the ranks form an ordinal. -/
theorem isOrd_ran_wrk : IsOrd (ran (wrk R S)) := by
  have hm : ∀ {z}, z ∈ ran (wrk R S) ↔ ∃ x, x ∈ S ∧ z = app (wrk R S) x := fun {z} => by
    rw [mem_ran]
    constructor
    · rintro ⟨x, hx⟩
      have hxS := (opair_mem_prod.1 (h.isFunc_wrk.1 _ hx)).1
      exact ⟨x, hxS, (h.isFunc_wrk.opair_mem_iff hxS).1 hx⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, h.isFunc_wrk.opair_app_mem hx⟩
  refine ⟨fun y hy z hz => ?_, fun y hy => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hm.1 hy
    obtain ⟨w, hw, -, rfl⟩ := (h.isRkOn_wrk.mem_iff hx).1 hz
    exact hm.2 ⟨w, hw, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := hm.1 hy
    exact (h.isOrd_wrk hx).1

end IsWellOn

end Defs

@[defnu] protected theorem UT.wrk {n : ℕ} {f g : ∀ A : ZModel.{u}, (Fin n → A) → A} (hf : UT f) (hg : UT g) :
    UT fun A c => wrk (f A c) (g A c) := by unfold SetModel.wrk IsRkOn; prove_up

end SetModel
