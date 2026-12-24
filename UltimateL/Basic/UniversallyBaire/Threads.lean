module

public import UltimateL.Basic.UniversallyBaire.Absoluteness
public import UltimateL.Basic.SetTheory.Submodel

/-!
# Threads through sequences of sets, and countable completeness

* `Thr B`: a function `t` on `ω` with `t ↾ n ∈ B n` for all large `n`.
* `CC h`: every sequence `B` with `B n ∈ h n` for all `n` has a thread. For a tower of measures `h` this is countable completeness.
* `exists_ranks`: a sequence without threads has rank functions that decrease when a finite sequence is extended by one step.
* `IsCM κ Y U`: the closure properties of a `κ`-complete ultrafilter `U` on `Y` that involve families indexed by elements of `V_κ`.
* `EndEmb.cc_iff`: `CC` is absolute for an end embedding whose range is closed under countable sequences.
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] {n : ℕ}

section ZF

variable [IsZF V]

/-- `B` has a thread: a function `t` on `ω` with `t ↾ n ∈ B n` for all large `n`. -/
def Thr (B : V) : Prop := ∃ t, IsFn t omega ∧ ∃ m, m ∈ (omega : V) ∧ ∀ n, n ∈ (omega : V) → m ⊆ n → rst t n ∈ app B n

@[defn] protected theorem DP.thr {f : (Fin n → V) → V} (hf : DT f) : DP fun c => Thr (f c) := by unfold SetModel.Thr; prove_def

/-- Every sequence of elements of the sets `h n` has a thread. -/
def CC (h : V) : Prop := ∀ B, (∀ n, n ∈ (omega : V) → app B n ∈ app h n) → Thr B

@[defn] protected theorem DP.cc {f : (Fin n → V) → V} (hf : DT f) : DP fun c => CC (f c) := by unfold SetModel.CC; prove_def

theorem Thr.congr {B B' : V} (h : Thr B) (hB : ∀ n, n ∈ (omega : V) → app B n ⊆ app B' n) : Thr B' := by
  obtain ⟨t, ht, m, hm, h1⟩ := h
  exact ⟨t, ht, m, hm, fun n hn hmn => hB n hn _ (h1 n hn hmn)⟩

theorem CC.congr {h h' : V} (hc : CC h) (hh : ∀ n, n ∈ (omega : V) → app h n = app h' n) : CC h' := fun B hB =>
  hc B fun n hn => hh n hn ▸ hB n hn

theorem IsFn.rst {f x a : V} (hf : IsFn f x) (ha : a ⊆ x) : IsFn (rst f a) a := (IsFunc.rst hf ha).isFn

theorem IsFn.app_rst {f x a u : V} (hf : IsFn f x) (ha : a ⊆ x) (hu : u ∈ a) : app (SetModel.rst f a) u = app f u := IsFunc.app_rst hf ha hu

theorem rst_mono {f a b : V} (h : a ⊆ b) : rst f a ⊆ rst f b := fun p hp => by
  obtain ⟨h1, x, hx, h2⟩ := mem_rst_iff.1 hp
  exact mem_rst_iff.2 ⟨h1, x, h x hx, h2⟩

/-- A function with a larger domain restricts to each function that it contains. -/
theorem IsFn.eq_rst {s s' a b : V} (hs : IsFn s a) (hs' : IsFn s' b) (hab : a ⊆ b) (h : s ⊆ s') : s = SetModel.rst s' a :=
  hs.ext (hs'.rst hab) fun u hu => by
    rw [hs'.app_rst hab hu]
    exact ((hs'.opair_mem_iff (hab u hu)).1 (h _ (hs.opair_app_mem hu)))

/-- No sequence of sets descends in the membership relation from some point on. -/
theorem not_descending_from {F : V → V} (hF : DT fun c : Fin 1 → V => F (c 0)) {m : V} (hm : m ∈ (omega : V))
    (h : ∀ n, n ∈ (omega : V) → m ⊆ n → F (succ n) ∈ F n) : False := by
  have hB : ∀ z, z ∈ repl (sep omega fun n => m ⊆ n) F ↔ ∃ n, (n ∈ (omega : V) ∧ m ⊆ n) ∧ z = F n := fun z => by
    rw [mem_repl hF]; exact exists_congr fun n => and_congr_left fun _ => mem_sep
  obtain ⟨y, hy, h1⟩ := exists_disjoint (x := repl (sep omega fun n => m ⊆ n) F) (nonempty_iff.2 ⟨_, (hB _).2 ⟨m, ⟨hm, Subset.refl m⟩, rfl⟩⟩)
  obtain ⟨n, ⟨hn, hmn⟩, rfl⟩ := (hB y).1 hy
  exact h1 _ (h n hn hmn) ((hB _).2 ⟨_, ⟨succ_mem_omega hn, fun z hz => mem_succ.2 (.inl (hmn z hz))⟩, rfl⟩)

/-! ### Complete ultrafilters -/

/-- The closure properties of a `κ`-complete ultrafilter `U` on `Y`, for families indexed by elements of `V_κ`. -/
structure IsCM (κ Y U : V) : Prop where
  sub : ∀ Z, Z ∈ U → Z ⊆ Y
  up : ∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ Y → Z' ∈ U
  inter : ∀ I F, I ∈ Vs κ → (∀ i, i ∈ I → app F i ∈ U) → sep Y (fun y => ∀ i, i ∈ I → y ∈ app F i) ∈ U
  union : ∀ I F, I ∈ Vs κ → (∀ i, i ∈ I → app F i ⊆ Y) → sep Y (fun y => ∃ i, i ∈ I ∧ y ∈ app F i) ∈ U → ∃ i, i ∈ I ∧ app F i ∈ U

theorem isCM_iff {κ Y U : V} : IsCM κ Y U ↔ (∀ Z, Z ∈ U → Z ⊆ Y) ∧ (∀ Z Z', Z ∈ U → Z ⊆ Z' → Z' ⊆ Y → Z' ∈ U) ∧
    (∀ I F, I ∈ Vs κ → (∀ i, i ∈ I → app F i ∈ U) → sep Y (fun y => ∀ i, i ∈ I → y ∈ app F i) ∈ U) ∧
      ∀ I F, I ∈ Vs κ → (∀ i, i ∈ I → app F i ⊆ Y) → sep Y (fun y => ∃ i, i ∈ I ∧ y ∈ app F i) ∈ U → ∃ i, i ∈ I ∧ app F i ∈ U :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩

@[defn] protected theorem DP.isCM {f g h : (Fin n → V) → V} (hf : DT f) (hg : DT g) (hh : DT h) :
    DP fun c => IsCM (f c) (g c) (h c) := by simp only [isCM_iff]; prove_def

/-- The set of the ultrafilters `U` on `Y` with `IsCM κ Y U`. For an inaccessible cardinal `κ` these are the `κ`-complete ultrafilters on `Y`. -/
noncomputable def cms (κ Y : V) : V := sep (power (power Y)) (IsCM κ Y)

@[defn] protected theorem DT.cms {f g : (Fin n → V) → V} (hf : DT f) (hg : DT g) : DT fun c => cms (f c) (g c) := by
  unfold SetModel.cms; prove_def

theorem mem_cms {κ Y U : V} : U ∈ cms κ Y ↔ IsCM κ Y U := by
  rw [cms, mem_sep, mem_power]
  exact and_iff_right_of_imp fun h Z hZ => mem_power.2 (h.sub Z hZ)

/-! ### Absoluteness for classes that are closed under countable sequences -/

namespace EndEmb

variable {W : Type u} {U : Type v} [L.Structure W] [L.Structure U] [IsZF W] [IsZF U] (e : EndEmb W U)

theorem thr_iff (hc : ∀ g : U, IsFn g omega → (∀ n, n ∈ (omega : U) → ∃ a, e a = app g n) → ∃ a, e a = g) {B : W} : Thr (e B) ↔ Thr B := by
  constructor
  · rintro ⟨t, ht, m, hm, h⟩
    obtain ⟨m, hm', rfl⟩ := e.exists_omega hm
    obtain ⟨t, rfl⟩ := hc t ht fun k hk => by
      obtain ⟨k, hk', rfl⟩ := e.exists_omega hk
      obtain ⟨p, hp', hkp, hmp⟩ : ∃ p, p ∈ (omega : W) ∧ k ∈ p ∧ m ⊆ p := by
        rcases (isOrd_of_mem_omega (succ_mem_omega hk')).mem_or_subset (isOrd_of_mem_omega hm') with h1 | h1
        · exact ⟨m, hm', (isOrd_of_mem_omega hm').1 _ h1 _ (by simp), Subset.refl m⟩
        · exact ⟨succ k, succ_mem_omega hk', by simp, h1⟩
      have h2 := h (e p) (e.mem_omega_iff.2 hp') (e.subset_iff.2 hmp)
      rw [← e.map_app] at h2
      obtain ⟨s, -, hs⟩ := e.mem_map.1 h2
      exact ⟨app s k, by rw [e.map_app, ← hs, ht.app_rst (mem_omega_subset (e.mem_omega_iff.2 hp')) (e.mem_iff.2 hkp)]⟩
    refine ⟨t, by rwa [← e.map_omega, e.isFn_iff] at ht, m, hm', fun n hn hmn => ?_⟩
    have h2 := h (e n) (e.mem_omega_iff.2 hn) (e.subset_iff.2 hmn)
    rwa [← e.map_app, ← e.map_rst, e.mem_iff] at h2
  · rintro ⟨t, ht, m, hm, h⟩
    refine ⟨e t, by rw [← e.map_omega, e.isFn_iff]; exact ht, e m, e.mem_omega_iff.2 hm, fun n hn hmn => ?_⟩
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [← e.map_app, ← e.map_rst, e.mem_iff]
    exact h n hn' (e.subset_iff.1 hmn)

theorem cc_iff (hc : ∀ g : U, IsFn g omega → (∀ n, n ∈ (omega : U) → ∃ a, e a = app g n) → ∃ a, e a = g) {h : W} : CC (e h) ↔ CC h := by
  constructor
  · intro h1 B hB
    refine (e.thr_iff hc).1 (h1 (e B) fun n hn => ?_)
    obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
    rw [← e.map_app, ← e.map_app, e.mem_iff]
    exact hB n hn'
  · intro h1 B hB
    have hv : ∀ n, n ∈ (omega : U) → app (lam omega (app B)) n = app B n := fun n hn => app_lam hn
    obtain ⟨B₀, hB₀⟩ := hc (lam omega (app B)) (isFn_lam _) fun n hn => by
      have h2 := hB n hn
      obtain ⟨n, hn', rfl⟩ := e.exists_omega hn
      rw [← e.map_app] at h2
      obtain ⟨b, -, hb⟩ := e.mem_map.1 h2
      exact ⟨b, by rw [hv _ hn, hb]⟩
    have h3 : Thr (e B₀) := (e.thr_iff hc).2 (h1 B₀ fun n hn => by
      have hn' := e.mem_omega_iff.2 hn
      have h2 := hB (e n) hn'
      rwa [← hv _ hn', ← hB₀, ← e.map_app, ← e.map_app, e.mem_iff] at h2)
    exact h3.congr fun n hn => by rw [hB₀, hv n hn]; exact Subset.refl _

end EndEmb

end ZF

section ZFC

variable [IsZFC V]

/-- **The rank function of a sequence without threads.** It decreases when a finite sequence is extended by one step, and its values are sets of
its values. -/
theorem exists_rank {B Y : V} (h : ¬ Thr B) : ∃ c, IsFn c (prod omega Y) ∧
    (∀ x, x ∈ prod omega Y → ∀ z, z ∈ app c x → ∃ y, y ∈ prod omega Y ∧ z = app c y) ∧
    ∀ n, n ∈ (omega : V) → ∀ s s', s ∈ app B n → s' ∈ app B (succ n) → s ∈ Y → s' ∈ Y → IsFn s n → IsFn s' (succ n) → s ⊆ s' →
      app c (opair (succ n) s') ∈ app c (opair n s) := by
  let S : V := prod omega Y
  let R : V → V → Prop := fun y x => pfst y = succ (pfst x) ∧ psnd x ∈ app B (pfst x) ∧ psnd y ∈ app B (pfst y) ∧ IsFn (psnd x) (pfst x) ∧
    IsFn (psnd y) (pfst y) ∧ psnd x ⊆ psnd y
  have hR : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => R (f c) (g c) := fun hf hg => by prove_def
  obtain ⟨c, hc⟩ := exists_collapse (S := S) (R := R) (hR (.var 0) (.var 1)) fun D hD ⟨x₀, hx₀⟩ => by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf, hf0, h1⟩ := exists_dc (S := D) (R := fun _ x y => R y x) (hR (.var 2) (.var 1)) hx₀ fun _ _ x hx => hcon x hx
    refine h ?_
    let N : V → V := fun k => pfst (app f k)
    let d : V := lam omega fun k => psnd (app f k)
    have hd : ∀ k, k ∈ (omega : V) → app d k = psnd (app f k) := fun k hk => app_lam hk
    have hN : ∀ k, k ∈ (omega : V) → N k ∈ (omega : V) := fun k hk => by
      obtain ⟨a, b, ha, -, e⟩ := mem_prod.1 (hD _ (hf.app_mem hk))
      change pfst (app f k) ∈ _; rw [e, pfst_opair]; exact ha
    have hdk : ∀ k, k ∈ (omega : V) → IsFn (app d k) (N k) := fun k hk => by rw [hd k hk]; exact (h1 k hk).2.2.2.1
    let Z : V := bigU omega fun k => ran (app d k)
    obtain ⟨t, ht, ht1, -⟩ := exists_glue (c := d) (Y := Z) fun k hk => by
      have h2 := hdk k hk
      have h3 := hdk _ (succ_mem_omega hk)
      have hsk : N (succ k) = succ (N k) := (h1 k hk).1
      rw [h2.dom_eq, h3.dom_eq]
      refine ⟨hN k hk, h2.isFunc fun a ha => (mem_bigU).2 ⟨k, hk, mem_ran.2 ⟨a, h2.opair_app_mem ha⟩⟩, hsk, h2.eq_rst h3 ?_ ?_⟩
      · rw [hsk]; exact fun z hz => mem_succ.2 (.inl hz)
      · rw [hd k hk, hd _ (succ_mem_omega hk)]; exact (h1 k hk).2.2.2.2.2
    refine ⟨t, ht.isFn, N ∅, hN _ empty_mem_omega, fun n hn hmn => ?_⟩
    obtain ⟨k, hk, hkn⟩ : ∃ k, k ∈ (omega : V) ∧ N k = n := by
      refine omega_induction (P := fun n => N ∅ ⊆ n → ∃ k, k ∈ (omega : V) ∧ N k = n) (by prove_def) (fun h0 => ?_) (fun n hn ih h0 => ?_) hn hmn
      · exact ⟨∅, empty_mem_omega, eq_empty_iff.2 fun z hz => notMem_empty z (h0 z hz)⟩
      · rcases ((isOrd_of_mem_omega (hN _ empty_mem_omega)).subset_iff (isOrd_of_mem_omega hn).succ).1 h0 with h2 | h2
        · obtain ⟨k, hk, h3⟩ := ih (((isOrd_of_mem_omega (hN _ empty_mem_omega)).mem_succ_iff (isOrd_of_mem_omega hn)).1 h2)
          exact ⟨succ k, succ_mem_omega hk, ((h1 k hk).1).trans (congrArg succ h3)⟩
        · exact ⟨∅, empty_mem_omega, h2⟩
    have h2 := ht1 k hk
    rw [(hdk k hk).dom_eq, hkn] at h2
    rw [← h2, hd k hk, ← hkn]
    exact (h1 k hk).2.1
  refine ⟨lam S (app c), isFn_lam _, fun x hx z hz => ?_, fun n hn s s' hs hs' hsY hsY' hsn hsn' hss => ?_⟩
  · rw [app_lam hx] at hz
    obtain ⟨y, hy, -, rfl⟩ := (hc x hx z).1 hz
    exact ⟨y, hy, (app_lam hy).symm⟩
  · have h1 : opair n s ∈ S := opair_mem_prod.2 ⟨hn, hsY⟩
    have h2 : opair (succ n) s' ∈ S := opair_mem_prod.2 ⟨succ_mem_omega hn, hsY'⟩
    rw [app_lam h1, app_lam h2, hc _ h1]
    exact ⟨_, h2, by simp only [R, pfst_opair, psnd_opair]; exact ⟨trivial, hs, hs', hsn, hsn', hss⟩, rfl⟩

/-- The rank function belongs to `V_μ` when the finite sequences come from a set of `V_μ` of size less than `μ`. -/
theorem rank_mem_Vs {c S μ : V} (hμ : SmallCard μ) (hSμ : SizeLt S μ)
    (h : ∀ x, x ∈ S → ∀ z, z ∈ app c x → ∃ y, y ∈ S ∧ z = app c y) : ∀ x, x ∈ S → app c x ∈ Vs μ := by
  have key : ∀ w x, x ∈ S → w = app c x → w ∈ Vs μ := fun w => by
    refine mem_induction (P := fun w => ∀ x, x ∈ S → w = app c x → w ∈ Vs μ) (by prove_def) (fun w ih x hx hw => ?_) w
    have h1 : w ⊆ repl S (app c) := fun z hz => by
      obtain ⟨y, hy, rfl⟩ := h x hx z (hw ▸ hz); exact mem_repl_of_mem hy
    refine hμ.mem_Vs (SmallCard.subset h1 (SmallCard.repl (by prove_def) hSμ)) fun z hz => ?_
    obtain ⟨y, hy, h2⟩ := h x hx z (hw ▸ hz)
    exact ih z hz y hy h2
  exact fun x hx => key _ x hx rfl

/-- **The ranks of a sequence without threads**, one function for each length. -/
theorem exists_ranks {B Y : V} (h : ¬ Thr B) : ∃ r, (∀ n, n ∈ (omega : V) → IsFn (app r n) Y) ∧
    (∀ μ, SmallCard μ → Y ∈ Vs μ → SizeLt Y μ → ∀ n, n ∈ (omega : V) → app r n ∈ Vs μ) ∧
    ∀ n, n ∈ (omega : V) → ∀ s s', s ∈ app B n → s' ∈ app B (succ n) → s ∈ Y → s' ∈ Y → IsFn s n → IsFn s' (succ n) → s ⊆ s' →
      app (app r (succ n)) s' ∈ app (app r n) s := by
  obtain ⟨c, -, hc, hc'⟩ := exists_rank (Y := Y) h
  let r : V := lam omega fun n => lam Y fun s => app c (opair n s)
  have hr : ∀ n, n ∈ (omega : V) → app r n = lam Y fun s => app c (opair n s) := fun n hn => app_lam hn
  refine ⟨r, fun n hn => hr n hn ▸ isFn_lam _, fun μ hμ hY hYμ n hn => ?_, fun n hn s s' hs hs' hsY hsY' h1 h2 h3 => ?_⟩
  · have hl := hμ.1.1
    have h1 := rank_mem_Vs hμ (hμ.prod hμ.omega_lt hYμ) hc
    rw [hr n hn]
    refine hμ.mem_Vs (SmallCard.repl (F := fun s => opair s (app c (opair n s))) (by prove_def) hYμ) fun p hp => ?_
    obtain ⟨s, hs, rfl⟩ := (mem_lam).1 hp
    exact opair_mem_Vs hl (isTrans_Vs hl.1 _ hY s hs) (h1 _ (opair_mem_prod.2 ⟨hn, hs⟩))
  · rw [hr n hn, hr _ (succ_mem_omega hn), app_lam hsY, app_lam hsY']
    exact hc' n hn s s' hs hs' hsY hsY' h1 h2 h3

end ZFC

end SetModel
