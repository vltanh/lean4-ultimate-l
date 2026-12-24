module

public import UltimateL.Basic.Determinacy.CofinalEmbeddings
public import UltimateL.Basic.Determinacy.Games

/-!
# The construction of Martin and Steel

* `MSys A B D Γ Z R c c' S ν l Y`: a system of measures `ν_s` on `Z`, for the finite sequences `s` of elements of `S`. The measure `ν_s` of a sequence of length `n > 0` projects
  to the measure of `s ↾ l(s)`, for some `l(s) < n`, by the relation `Γ`.
* `Rec`: the data of one round: a model `O`, an element `g`, and an elastic set `K` for the type of `g`.
* `RelM`: the model `M` of a later round agrees with `O`, and almost all `f` in `M` have the type of `g` in `O`.
* `Stp`: the two ultrapowers of a round.
* `MSys.step`: every round can be extended by another one.

## References

* D. A. Martin, J. R. Steel, *A proof of projective determinacy*, J. Amer. Math. Soc. 2 (1989).
* I. Neeman, *Determinacy in L(ℝ)*, Handbook of Set Theory, Section 5.
-/

@[expose] public section

open FirstOrder FirstOrder.Language

namespace SetModel

universe u

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- The measures `ν_s` on `Z`, for the finite sequences `s` of elements of `S`, with the projections given by `Γ` and `l`. The set `Y` contains the functions from `Z` to the
heights up to `c`. -/
structure MSys (A B D Γ Z R c c' S ν l Y : V) : Prop where
  mc : MC A D Γ Z R c c'
  B_mem : B ∈ D
  seqs : FinSeq S ⊆ B
  ν_mem : ν ∈ A
  l_mem : ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → app l s ∈ dom s
  cpl : ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → CplM A (app ν s) D
  prj : ∀ s, s ∈ FinSeq S → dom s ≠ ∅ → PrjM (app ν s) (app ν (rst s (app l s))) Γ s
  rel : ∀ s f g, opair s (opair f g) ∈ Γ → f ∈ Z ∧ g ∈ Z
  ne : ∀ s, s ∈ FinSeq S → ∀ X, X ∈ app ν s → (∃ f, f ∈ X) ∧ X ⊆ Z
  root : ∃ g, g ∈ Z ∧ upair g g ∈ app ν ∅
  Y_mem : Y ∈ A
  Y_iff : ∀ F, F ∈ A → (F ∈ Y ↔ IsFunc F Z (succ c))

/-- The set `K` is elastic in `O` for the element `g`, and `w` is the type of `g` over the larger set `K'`. -/
def Rec (A B D Γ Z c O e g K K' w G : V) : Prop := GE A B e O ∧ g ∈ app e Z ∧ B ∈ K ∧ K ∈ K' ∧ GL (app e D) K' ∧ K' ∈ G ∧ GL (app e D) G ∧
  Elastic (app e D) K (nx₂ O (app e c)) (tu g (app e c) (app e D) (app e Γ)) ∧ Ty O (app e D) (app e Γ) K' g (app e c) w ∧ w ∈ G

@[defn] protected theorem DP.rec {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) (h₁₀ : DT f₁₀) (h₁₁ : DT f₁₁) (h₁₂ : DT f₁₂) :
    DP fun c => Rec (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) (f₁₀ c) (f₁₁ c) (f₁₂ c) := by unfold SetModel.Rec; prove_def

/-- The model `M` agrees with `O` on `G`, and `F(f)` has with almost all `f` the type `w`. -/
def RelM (D Γ U M j F O K' w G : V) : Prop := AgP O M G ∧ G ∈ app j D ∧ ∃ X, X ∈ app j U ∧ ∀ f, f ∈ X → Ty M (app j D) (app j Γ) K' f (app F f) w

@[defn] protected theorem DP.relM {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅)
    (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) : DP fun c => RelM (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) := by
  unfold SetModel.RelM; prove_def

/-- `F(f) ∈ F'(g)` for almost all `f`, for some `g` that is related to `f`. -/
def LowM (Γ U s j F F' : V) : Prop := ∃ X, X ∈ app j U ∧ ∀ f, f ∈ X → ∃ g, opair s (opair f g) ∈ app j Γ ∧ app F f ∈ app F' g

@[defn] protected theorem DP.lowM {f₀ f₁ f₂ f₃ f₄ f₅ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄) (h₅ : DT f₅) :
    DP fun c => LowM (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) := by unfold SetModel.LowM; prove_def

/-- The first ultrapower of a round, `O'` with the embedding `e'`, by the extender `E` of the model `M` that is applied to the model `O` of an earlier round. -/
def Stp₁ (D Γ s M j O e g K G O' e' g' C W E v H T : V) : Prop := StrCtx O M (app j D) W E K C ∧ IsUlt E (power K ∩ app j D) K C O O' v ∧ e' = cmp (ultEmb O K v) e ∧
  opair s (opair g' (app (ultEmb O K v) g)) ∈ app e' Γ ∧ G ∈ T ∧ T ∈ H ∧ GL (app j D) H ∧ H ∈ C

@[defn] protected theorem DP.stp₁ {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ f₁₃ f₁₄ f₁₅ f₁₆ f₁₇ f₁₈ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) (h₁₀ : DT f₁₀) (h₁₁ : DT f₁₁) (h₁₂ : DT f₁₂) (h₁₃ : DT f₁₃) (h₁₄ : DT f₁₄) (h₁₅ : DT f₁₅) (h₁₆ : DT f₁₆)
    (h₁₇ : DT f₁₇) (h₁₈ : DT f₁₈) : DP fun c => Stp₁ (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) (f₁₀ c) (f₁₁ c) (f₁₂ c) (f₁₃ c) (f₁₄ c) (f₁₅ c) (f₁₆ c) (f₁₇ c)
      (f₁₈ c) := by unfold SetModel.Stp₁; prove_def

/-- The second ultrapower of a round, `M'` with the embedding `j'`, by the extender `E` of the model `O'` that is applied to `M`. -/
def Stp₂ (D n M j u O' e' G' M' j' u' H T C W E v : V) : Prop := StrCtx M O' (app e' D) W E T C ∧ IsUlt E (power T ∩ app e' D) T C M M' v ∧ j' = cmp (ultEmb M T v) j ∧
  rst u' (succ n) = app (ultEmb M T v) u ∧ H ∈ G' ∧ G' ∈ C

@[defn] protected theorem DP.stp₂ {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ f₉ f₁₀ f₁₁ f₁₂ f₁₃ f₁₄ f₁₅ f₁₆ : (Fin n → V) → V} (h₀ : DT f₀) (h₁ : DT f₁) (h₂ : DT f₂) (h₃ : DT f₃) (h₄ : DT f₄)
    (h₅ : DT f₅) (h₆ : DT f₆) (h₇ : DT f₇) (h₈ : DT f₈) (h₉ : DT f₉) (h₁₀ : DT f₁₀) (h₁₁ : DT f₁₁) (h₁₂ : DT f₁₂) (h₁₃ : DT f₁₃) (h₁₄ : DT f₁₄) (h₁₅ : DT f₁₅) (h₁₆ : DT f₁₆) :
    DP fun c => Stp₂ (f₀ c) (f₁ c) (f₂ c) (f₃ c) (f₄ c) (f₅ c) (f₆ c) (f₇ c) (f₈ c) (f₉ c) (f₁₀ c) (f₁₁ c) (f₁₂ c) (f₁₃ c) (f₁₄ c) (f₁₅ c) (f₁₆ c) := by unfold SetModel.Stp₂; prove_def

namespace MSys

variable {A B D Γ Z R c c' S ν l Y : V} (h : MSys A B D Γ Z R c c' S ν l Y)

include h

theorem B_mem_A : B ∈ A := h.mc.mdl.trans _ h.mc.gl.1.mem _ h.B_mem

theorem D_mem_A : D ∈ A := h.mc.gl.1.mem

theorem c_mem_A : c ∈ A := h.mc.lvlc.mem

theorem Γ_mem_A : Γ ∈ A := h.mc.mdl.trans _ h.c_mem_A _ h.mc.Γ_mem_c

theorem Z_mem_A : Z ∈ A := h.mc.mdl.trans _ h.c_mem_A _ h.mc.Z_mem_c

theorem s_mem_A {s : V} (hs : s ∈ FinSeq S) : s ∈ A := h.mc.mdl.trans _ h.B_mem_A _ (h.seqs _ hs)

theorem U_mem_A {s : V} (hs : s ∈ FinSeq S) : app ν s ∈ A := h.mc.mdl.app_mem h.ν_mem (h.s_mem_A hs)

section

variable {j M : V} (hj : GE A B j M)

include hj

theorem ne_map {s X : V} (hs : s ∈ FinSeq S) (hX : X ∈ app j (app ν s)) : (∃ f, f ∈ X) ∧ X ⊆ app j Z := by
  have h1 := (hj.emb.d0 (p := fun _ c => ∀ X, X ∈ c 0 → (∃ f, f ∈ X ∧ f ∈ X) ∧ ∀ f, f ∈ X → f ∈ c 1) (by prove_dl) (c := ![app ν s, Z])
    (forall_vecCons (h.U_mem_A hs) (forall_vecCons h.Z_mem_A forall_vecEmpty))).2 fun X hX => let ⟨⟨f, hf⟩, h2⟩ := h.ne s hs X hX; ⟨⟨f, hf, hf⟩, h2⟩
  obtain ⟨⟨f, hf, -⟩, h2⟩ := h1 X hX
  exact ⟨⟨f, hf⟩, h2⟩

theorem rel_map {s f g : V} (hfg : opair s (opair f g) ∈ app j Γ) : f ∈ app j Z ∧ g ∈ app j Z := by
  obtain ⟨L, hL, hL', h1⟩ := hj.emb.exists_lvl (c := ![Γ]) (forall_vecCons h.Γ_mem_A forall_vecEmpty)
  have h2 := (hj.emb.d0 (p := fun _ c => ∀ s, s ∈ c 0 → ∀ f, f ∈ c 0 → ∀ g, g ∈ c 0 → GmW (c 1) s f g → f ∈ c 2 ∧ g ∈ c 2) (by prove_dl) (c := ![L, Γ, Z])
    (forall_vecCons hL (forall_vecCons h.Γ_mem_A (forall_vecCons h.Z_mem_A forall_vecEmpty)))).2 fun s _ f _ g _ h3 => h.rel s f g (gmW_iff.1 h3)
  have h3 := mem_of_rel (hj.emb.lvl L hL hL').trans (hj.emb.map_mem hL h.mc.mdl.trans (h1 0)) hfg
  exact h2 s h3.1 f h3.2.1 g h3.2.2 (gmW_iff.2 hfg)

theorem mem_Y_iff {F : V} (hF : F ∈ M) : F ∈ app j Y ↔ IsFunc F (app j Z) (succ (app j c)) := by
  obtain ⟨Q, hQ, hFQ⟩ := hj.cof F hF
  have hc := h.c_mem_A
  have hc' : succ c ∈ A := by
    obtain ⟨L, hL, h1, -⟩ := h.mc.mdl.exists_lvl ![c] (forall_vecCons hc forall_vecEmpty) c hc
    exact h.mc.mdl.trans _ hL.mem _ (hL.union_mem h1 (hL.pair _ h1 _ h1))
  have h2 := (hj.emb.d0 (p := fun _ c => ∀ F, F ∈ c 0 → (F ∈ c 1 ↔ IsFunc F (c 2) (c 3))) (.ball ⟨_, fun _ _ => rfl⟩ (.iff (.mem ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩)
    (.isFunc ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩ ⟨_, fun _ _ => rfl⟩))) (c := ![Q, Y, Z, succ c]) (forall_vecCons hQ.mem (forall_vecCons h.Y_mem (forall_vecCons h.Z_mem_A
      (forall_vecCons hc' forall_vecEmpty))))).2 fun F hF => h.Y_iff F (h.mc.mdl.trans _ hQ.mem _ hF)
  have h3 := h2 F hFQ
  change F ∈ app j Y ↔ IsFunc F (app j Z) (app j (succ c)) at h3
  rwa [hj.emb.map_succ hc hc'] at h3

end

end MSys

end ZF

section ZFC

variable [IsZFC V]

namespace MSys

variable {A B D Γ Z R c c' S ν l Y : V} (h : MSys A B D Γ Z R c c' S ν l Y)

include h

/-- **Every round can be extended by another one.** -/
theorem step {M j u s n : V} {O e g K K' w G : V → V} (hs : s ∈ FinSeq S) (hd : dom s = succ n) (hn : n ∈ (omega : V)) (hj : GE A B j M) (hu : IsFunc u (succ n) (app j Y))
    (hrec : ∀ i, i ∈ succ n → Rec A B D Γ Z c (O i) (e i) (g i) (K i) (K' i) (w i) (G i))
    (hrel : ∀ i, i ∈ succ n → RelM D Γ (app ν (rst s i)) M j (app u i) (O i) (K' i) (w i) (G i))
    (hG : ∀ i, i ∈ succ n → G i = G n ∨ G i ∈ G n)
    (hlow : ∀ i, i ∈ succ n → i ≠ ∅ → LowM Γ (app ν (rst s i)) (rst s i) j (app u i) (app u (app l (rst s i)))) :
    ∃ M' j' u' O' e' g' K₁ K₁' w' G' C W E v H T C' W' E' v',
      Stp₁ D Γ s M j (O (app l s)) (e (app l s)) (g (app l s)) (K (app l s)) (G n) O' e' g' C W E v H T ∧ Stp₂ D n M j u O' e' G' M' j' u' H T C' W' E' v' ∧
      GE A B j' M' ∧ IsFunc u' (succ (succ n)) (app j' Y) ∧ Rec A B D Γ Z c O' e' g' K₁ K₁' w' G' ∧ RelM D Γ (app ν s) M' j' (app u' (succ n)) O' K₁' w' G' ∧
      (∀ i, i ∈ succ n → RelM D Γ (app ν (rst s i)) M' j' (app u' i) (O i) (K' i) (w i) (G i) ∧ G i ∈ G') ∧
      LowM Γ (app ν s) s j' (app u' (succ n)) (app u' (app l s)) ∧
      ∀ i, i ∈ succ n → i ≠ ∅ → LowM Γ (app ν (rst s i)) (rst s i) j' (app u' i) (app u' (app l (rst s i))) := by
  have hA := h.mc.mdl
  have hsn : succ n ≠ ∅ := succ_ne_empty n
  have hl : app l s ∈ succ n := hd ▸ h.l_mem s hs (hd ▸ hsn)
  have hnn : n ∈ succ n := mem_succ.2 (.inr rfl)
  have hsA := h.s_mem_A hs
  have hjs : app j s = s := hj.fix _ (h.seqs _ hs)
  have hUA := h.U_mem_A hs
  have hrs : ∀ {i}, i ∈ succ n → rst s i ∈ FinSeq S := fun {i} hi => by
    obtain ⟨k, hk, h1⟩ := mem_FinSeq.1 hs
    obtain rfl : k = succ n := h1.dom_eq.symm.trans hd
    exact mem_FinSeq.2 ⟨i, (isOrd_omega.1 _ hk _ hi : _), h1.rst ((isOrd_of_mem_omega hk).1 _ hi)⟩
  obtain ⟨hge, hgZ, hBK, hKK', hK'gl, hK'G, hGgl, hel, hty, hwG⟩ := hrec _ hl
  obtain ⟨hag, hGD, X, hX, hXty⟩ := hrel _ hl
  have hOc := hge.mc h.mc
  have hMc := hj.mc h.mc
  have hM := hj.mdl
  have hGn := (hrec n hnn).2.2.2.2.2.2.1.1
  have hK'n : K' (app l s) ∈ G n := by
    rcases hG _ hl with h1 | h1
    · exact h1 ▸ hK'G
    · exact hGn.trans _ h1 _ hK'G
  have hGO : IsLvl (O (app l s)) (G (app l s)) := (IsLvl.iff_of_mem hge.mdl.trans hOc.gl.1 hGgl.1.mem).2 hGgl.1
  have hK'D : K' (app l s) ∈ app j D := hMc.gl.1.trans _ hGD _ hK'G
  have hK'M : GL (app j D) (K' (app l s)) := ⟨(IsLvl.iff_of_mem hM.trans hMc.gl.1 hK'D).1 ((hag.isLvl_iff hge.mdl.trans hM.trans hGO hK'G).1
    ((IsLvl.iff_of_mem hge.mdl.trans hOc.gl.1 hK'gl.1.mem).2 hK'gl.1)), hK'gl.2⟩
  have hFY := hu.app_mem hl
  have hFM := hM.trans _ (hj.emb.mem h.Y_mem) _ hFY
  have hUM := hj.emb.mem hUA
  have hprj := (h.prj s hs (hd ▸ hsn)).map hj.emb hUA (h.U_mem_A (hrs hl)) h.Γ_mem_A hsA
  rw [hjs] at hprj
  have hXM : X ∈ M := hM.trans _ (hj.emb.mem (h.U_mem_A (hrs hl))) _ hX
  have hsK : s ∈ K (app l s) := hel.2.1.1.trans _ hBK _ (h.seqs _ hs)
  obtain ⟨T, T', u₀, Yy, H, C, W, E, hYy, h1, hTgl, hTT', hGT, hT'gl, hT'H, hHgl, hHC, hE, hnext⟩ := round₁ hOc hM hMc.wd ((h.cpl s hs (hd ▸ hsn)).map hj.emb hj.cof hA hUA h.D_mem_A)
    (fun Y hY => (h.ne_map hj hs hY).1) hprj hUM hX hXM hFM (hj.emb.mem h.Γ_mem_A) (hrel n hnn).2.1 hK'n hKK' hsK hK'M hK'gl.1.mem hel
    (hOc.lvlc.trans _ hOc.Z_mem_c _ hgZ) (hag.mono hge.mdl.trans hM.trans hGgl.1.trans hK'G) hty hXty
  -- the first ultrapower
  obtain ⟨O', v, hv⟩ := hE.exists_isUlt
  obtain ⟨g', hg'Γ, hu₀⟩ := hnext O' v hv
  have hi := hE.pEmb hv
  have hO' := hE.isMdl hv
  have hKt := hel.2.1.1.trans
  have hge' : GE A B (cmp (ultEmb (O (app l s)) (K (app l s)) v) (e (app l s))) O' := hge.comp hA hi (hE.cofin hv) hO' (hA.trans _ h.B_mem_A)
    fun x hx => hE.app_eq hv (hKt _ hBK _ hx)
  have happ : ∀ {x}, x ∈ A → app (ultEmb (O (app l s)) (K (app l s)) v) (app (e (app l s)) x) = app (cmp (ultEmb (O (app l s)) (K (app l s)) v) (e (app l s))) x :=
    fun hx => (app_cmp_of_isFunc hge.emb.func hx).symm
  rw [happ h.Γ_mem_A] at hg'Γ
  rw [happ h.c_mem_A, happ h.D_mem_A, happ h.Γ_mem_A] at hu₀
  have hO'c := hge'.mc h.mc
  have hg'Z := (h.rel_map hge' hg'Γ).1
  have hTH := hHgl.1.trans _ hT'H _ hTT'
  have hS₁ : Stp₁ D Γ s M j (O (app l s)) (e (app l s)) (g (app l s)) (K (app l s)) (G n) O' (cmp (ultEmb (O (app l s)) (K (app l s)) v) (e (app l s))) g' C W E v H T :=
    ⟨hE, hv, rfl, hg'Γ, hGT, hTH, hHgl, hHC⟩
  generalize cmp (ultEmb (O (app l s)) (K (app l s)) v) (e (app l s)) = e' at hge' happ hg'Γ hu₀ hO'c hg'Z hS₁
  have hHO : H ∈ app e' D := by
    rw [← happ h.D_mem_A]
    exact (hi.map_GL hge.mdl hO' hOc.gl).1.trans _ (hi.map_mem hOc.gl.1.mem hge.mdl.trans hel.1) _ (hE.sub_app hv _ hHC)
  -- the second ultrapower
  have hF : ∀ f, f ∈ X → app (app u (app l s)) f ⊆ app j c := fun f hf => by
    rcases mem_succ.1 (((h.mem_Y_iff hj hFM).1 hFY).app_mem ((h.ne_map hj (hrs hl) hX).2 _ hf)) with h2 | h2
    · exact hMc.lvlc.trans _ h2
    · rw [h2]; exact Subset.refl _
  obtain ⟨K₁, K₁', w', G', C', W', E', hK₁, hHK₁, hKK₁, hK₁', hty', hK₁'G, hw'G, hG'gl, hG'C, hE', hnext'⟩ := round₂ (Z := app j Z) hO'c hM hMc.gl (hM.trans _ hUM _ hYy)
    (h.ne_map hj hs hYy).2 (hj.emb.mem h.Z_mem_A) hXM hFM (hM.trans _ (hj.emb.mem h.B_mem_A) _ (hjs ▸ hj.emb.map_mem h.B_mem_A hA.trans (h.seqs _ hs))) (hj.emb.mem h.Γ_mem_A)
    (h.ne_map hj hs hYy).1 hMc.lvlc hF (fun f hf => let ⟨g₁, h2, h3, h4⟩ := h1 f hf; ⟨g₁, h2, h3, (hXty _ h2).1.1, (hXty _ h2).1.2.1, (hXty _ h2).1.2.2.1, h4⟩)
    hT'H hHgl hHO (hE.agP hv hHC) (hO'c.lvlR.trans _ hO'c.Z_mem _ hg'Z) hu₀
  obtain ⟨M', v', hv'⟩ := hE'.exists_isUlt
  obtain ⟨F', hF', hF'1, hF'2⟩ := hnext' M' v' hv'
  have hi' := hE'.pEmb hv'
  have hM' := hE'.isMdl hv'
  have hGnT : ∀ {i}, i ∈ succ n → G i ∈ T := fun hi => by
    rcases hG _ hi with h2 | h2
    · exact h2 ▸ hGT
    · exact hTgl.1.trans _ hGT _ h2
  have hfix : ∀ {x}, x ∈ T → app (ultEmb M T v') x = x := fun hx => hE'.app_eq hv' hx
  have hBT : B ∈ T := hTgl.1.trans _ hGT _ (hGn.trans _ hK'n _ (hK'gl.1.trans _ hKK' _ hBK))
  have hgj' : GE A B (cmp (ultEmb M T v') j) M' := hj.comp hA hi' (hE'.cofin hv') hM' (hA.trans _ h.B_mem_A) fun x hx => hfix (hTgl.1.trans _ hBT _ hx)
  have happ' : ∀ {x}, x ∈ A → app (ultEmb M T v') (app j x) = app (cmp (ultEmb M T v') j) x := fun hx => (app_cmp_of_isFunc hj.emb.func hx).symm
  -- the new functions
  have hnω := succ_mem_omega hn
  have hYM := hj.emb.mem h.Y_mem
  have huM : u ∈ M := hi'.dom.seq _ (mem_FinSeq.2 ⟨_, hnω, hu.isFn.isFunc fun i hi => hM.trans _ hYM _ (hu.app_mem hi)⟩)
  have hnV : succ n ∈ Vs (omega : V) := omega_subset_Vs hnω
  have hu1 : IsFunc (app (ultEmb M T v') u) (succ n) (app (cmp (ultEmb M T v') j) Y) := by
    have h2 := (hi'.map_isFunc huM (hi'.dom.fin _ hnV) hYM).2 hu
    rwa [hi'.fix _ hnV, happ' h.Y_mem] at h2
  have hF'Y : F' ∈ app (cmp (ultEmb M T v') j) Y := by
    rw [h.mem_Y_iff hgj' hF', ← happ' h.Z_mem_A, ← happ' h.c_mem_A]
    exact hF'1.isFn.isFunc fun x hx => mem_succ.2 (.inl (hF'1.app_mem hx))
  have hu' := isFunc_snoc hu1 hF'Y
  have hui : ∀ {i}, i ∈ succ n → app (snoc (app (ultEmb M T v') u) F') i = app (ultEmb M T v') (app u i) := fun {i} hi => by
    have h2 : i ∈ Vs (omega : V) := omega_subset_Vs (isOrd_omega.1 _ hnω _ hi)
    rw [app_snoc_of_mem hu1 hF'Y hi, hi'.map_app' hM huM (hi'.dom.fin _ h2), hi'.fix _ h2]
  have hul : app (snoc (app (ultEmb M T v') u) F') (succ n) = F' := app_snoc_last hu1 hF'Y
  have hHG' : H ∈ G' := hG'gl.1.trans _ hK₁'G _ (hK₁'.1.trans _ hKK₁ _ hHK₁)
  have hS₂ : Stp₂ D n M j u O' e' G' M' (cmp (ultEmb M T v') j) (snoc (app (ultEmb M T v') u) F') H T C' W' E' v' :=
    ⟨hE', hv', rfl, hu1.rst_snoc hF'Y, hHG', hG'C⟩
  have hUU : ∀ {s i : V}, s ∈ FinSeq S → i ∈ app j (app ν s) → app (ultEmb M T v') i ∈ app (cmp (ultEmb M T v') j) (app ν s) := fun hs hi => by
    rw [← happ' (h.U_mem_A hs)]; exact hi'.map_mem (hj.emb.mem (h.U_mem_A hs)) hM.trans hi
  have hsT : s ∈ T := hTgl.1.trans _ hBT _ (h.seqs _ hs)
  rw [happ' h.D_mem_A, happ' h.Γ_mem_A, hfix hsT] at hF'2
  refine ⟨M', _, _, O', e', g', K₁, K₁', w', G', C, W, E, v, H, T, C', W', E', v', hS₁, hS₂, hgj', hu', ?_, ?_, fun i hi => ?_, ?_, fun i hi hi0 => ?_⟩
  · exact ⟨hge', hg'Z, hK₁.2.1.1.trans _ hHK₁ _ (hHgl.1.trans _ hTH _ hBT), hKK₁, hK₁', hK₁'G, hG'gl, hK₁, hty', hw'G⟩
  · refine ⟨hE'.agP hv' hG'C, ?_, _, hUU hs hYy, fun f hf => ?_⟩
    · rw [← happ' h.D_mem_A]
      exact (hi'.map_GL hM hM' hMc.gl).1.trans _ (hi'.map_mem hMc.gl.1.mem hM.trans hTgl.1.mem) _ (hE'.sub_app hv' _ hG'C)
    · rw [hul]; exact (hF'2 f hf).1
  · obtain ⟨h2, h3, X', hX', h4⟩ := hrel i hi
    have hri := hrec i hi
    have hGiT := hGnT hi
    have hGi := hri.2.2.2.2.2.2.1.1.trans
    have hKi : K' i ∈ T := hTgl.1.trans _ hGiT _ hri.2.2.2.2.2.1
    have hwi : w i ∈ T := hTgl.1.trans _ hGiT _ hri.2.2.2.2.2.2.2.2.2
    have hGiH := hHgl.1.trans _ hTH _ hGiT
    refine ⟨⟨(h2.trans (hE.agP hv (hE.hC.1.trans _ hHC _ hGiH))).trans (hE'.agP hv' (hE'.hC.1.trans _ hE'.mem _ hGiT)), ?_, _, hUU (hrs hi) hX', fun f hf => ?_⟩,
      hG'gl.1.trans _ hHG' _ hGiH⟩
    · have h5 := hi'.map_mem (hj.emb.mem h.D_mem_A) hM.trans h3
      rwa [hfix hGiT, happ' h.D_mem_A] at h5
    · have hFi := hM.trans _ hYM _ (hu.app_mem hi)
      have h5 := hi'.map_ty hM hM' (hj.emb.mem h.D_mem_A) (hj.emb.mem h.Γ_mem_A) (hMc.gl.1.trans _ h3 _ hri.2.2.2.2.2.1) (hM.trans _ (hj.emb.mem (h.U_mem_A (hrs hi))) _ hX') hFi
        (hM.trans _ hMc.gl.1.mem _ (hMc.gl.1.trans _ hTgl.1.mem _ hwi)) h4 f hf
      rwa [happ' h.D_mem_A, happ' h.Γ_mem_A, hfix hKi, hfix hwi, ← hui hi] at h5
  · refine ⟨_, hUU hs hYy, fun f hf => ?_⟩
    obtain ⟨-, g₁, -, h2, h3⟩ := hF'2 f hf
    rw [hul, hui hl]
    exact ⟨g₁, h2, h3⟩
  · obtain ⟨X', hX', h2⟩ := hlow i hi hi0
    have hrsi := hrs hi
    have hdi : dom (rst s i) = i := by
      obtain ⟨k, hk, h1⟩ := mem_FinSeq.1 hs
      obtain rfl : k = succ n := h1.dom_eq.symm.trans hd
      exact (h1.rst ((isOrd_of_mem_omega hk).1 _ hi)).dom_eq
    have hli : app l (rst s i) ∈ succ n := by
      have h3 := h.l_mem _ hrsi (hdi.symm ▸ hi0)
      rw [hdi] at h3
      exact (isOrd_of_mem_omega hnω).1 _ hi _ h3
    refine ⟨_, hUU hrsi hX', fun f hf => ?_⟩
    have hsM : rst s i ∈ M := by rw [← hj.fix _ (h.seqs _ hrsi)]; exact hj.emb.mem (h.s_mem_A hrsi)
    have h5 := hi'.map_low (hj.emb.mem h.Γ_mem_A) hsM (hM.trans _ (hj.emb.mem (h.U_mem_A hrsi)) _ hX') (hM.trans _ hYM _ (hu.app_mem hi)) (hM.trans _ hYM _ (hu.app_mem hli)) h2 f hf
    rwa [happ' h.Γ_mem_A, hfix (hTgl.1.trans _ hBT _ (h.seqs _ hrsi)), ← hui hi, ← hui hli] at h5

end MSys

end ZFC

end SetModel
