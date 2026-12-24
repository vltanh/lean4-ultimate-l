module

public import UltimateL.Basic.SetTheory.DerivedMeasures
public import UltimateL.Basic.SetTheory.InnerMeasures

/-!
# Universally Baire sets of a small extension from measures of the ground model

Let `G` be generic for a partial order of `V_δ`, where `δ` is a Woodin cardinal, and let `A` be a universally Baire set of `V[G]`.
`Generic.exists_measures`: for every `α < δ` there is a limit ordinal `κ > α` such that `V_κ` contains the partial order and, if `A` is not empty,
there are a sequence `σ ∈ V[G]` of ultrafilters of `V` on `V_κ` that are closed under intersections of families that are indexed by elements of `V_κ` (`IsCM`), and a relation `E` between natural numbers and finite sequences with the following
property: a real `x` is in `A` if and only if for some `e : ω → ω` the sequence `σ ∘ e` is countably complete (`CC`) and `(e n, x ↾ n) ∈ E` for all `n`.

This is a form of the theorem of Woodin that universally Baire sets are weakly homogeneously Suslin, with the measures in the ground model.
-/

@[expose] public section

namespace SetModel

universe u

variable {V : Type u} [L.Structure V]

section ZF

variable [IsZF V]

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

namespace Generic

/-- The relation "`p` forces that `z ∈ T`", for a set `T` of the extension. -/
theorem exists_decides_mem (T : G.Ext) : ∃ Q : V → V → Prop, (DP fun c : Fin 2 → V => Q (c 0) (c 1)) ∧
    ∀ z, (∃ p, p ∈ G ∧ Q p z) ↔ G.chkEmb z ∈ T := by
  obtain ⟨d, rfl⟩ := G.val_surjective T
  exact ⟨fun p z => FMem ℙ.P ℙ.R p (chk z) d, by prove_def, fun z => G.val_mem_val.symm⟩

theorem chkEmb_mem_Vs {δ x : V} (hδ : IsOrd δ) (hx : x ∈ Vs δ) : G.chkEmb x ∈ Vs (G.chkEmb δ) := by
  rw [mem_Vs (G.chkEmb.isOrd_iff.2 hδ), ← G.chkEmb.map_rk, G.chkEmb.mem_iff]; exact (mem_Vs hδ).1 hx

theorem app_liftS_chkEmb {A κ l μ N j : V} (h : StrongEmb A κ l μ N j)
    (happ : ∀ a, a ∈ Vs μ → app (G.liftS j (Vs μ)) (G.val a) = G.val (app j a)) {x : V} (hx : x ∈ Vs μ) :
    app (G.liftS j (Vs μ)) (G.chkEmb x) = G.chkEmb (app j x) := by
  have := h.isZT
  have h0 : (∅ : V) ∈ Vs μ := ord_mem_Vs h.card.1.1 (empty_mem_lim h.card.1.1)
  have h1 := h.emb.map_opair h.isTrans_Vs h.trans h0 hx
  rw [h.emb.map_empty h.isTrans_Vs h.trans] at h1
  change app _ (G.val (chk x)) = G.val (chk (app j x))
  exact (happ _ h1.1).trans (congrArg G.val h1.2)

end Generic

end ZF

section ZFC

variable [IsZFC V]

/-- A set of reals that is given by the sequences in a countable set `s` of measures is given by the subsequences of one sequence `σ` of measures. -/
theorem exists_subsequences {T δ A S s : V} (hT : IsTreeOn T δ) (hTA : proj T δ ⊆ A) (hsS : s ⊆ S) (hsω : s ≼ᶜ omega)
    (hs : ∀ x, x ∈ A → ∃ h, IsFunc h omega s ∧ CC h ∧ ∀ n, n ∈ (omega : V) → ∃ Z, Z ∈ app h n ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T) :
    (∀ x, x ∉ A) ∨ ∃ σ E : V, IsFunc σ omega S ∧ E ⊆ prod omega (fins (prod omega omega)) ∧ ∀ x, IsFunc x omega omega →
      (x ∈ A ↔ ∃ e, IsFunc e omega omega ∧ CC (lam omega fun n => app σ (app e n)) ∧
        ∀ n, n ∈ (omega : V) → opair (app e n) (rst x n) ∈ E) := by
  by_cases hAe : ∀ x, x ∉ A
  · exact .inl hAe
  push Not at hAe
  obtain ⟨x₀, hx₀⟩ := hAe
  obtain ⟨h₁, hh₁, -⟩ := hs x₀ hx₀
  obtain ⟨σ, hσ, hσs, hσ'⟩ := exists_enum_omega (app h₁ ∅) hsω
  have hσs' : ∀ k, k ∈ (omega : V) → app σ k ∈ s := fun k hk => (hσs k hk).elim id fun h => h ▸ hh₁.app_mem empty_mem_omega
  let E : V := sep (prod omega (fins (prod omega omega))) fun z => ∃ Z, Z ∈ app σ (pfst z) ∧ ∀ t, t ∈ Z → opair (psnd z) t ∈ T
  have hE : ∀ {k r}, opair k r ∈ E ↔ (k ∈ (omega : V) ∧ r ∈ fins (prod omega omega)) ∧ ∃ Z, Z ∈ app σ k ∧ ∀ t, t ∈ Z → opair r t ∈ T := fun {k r} => by
    change opair k r ∈ sep _ _ ↔ _
    rw [mem_sep, opair_mem_prod]; simp only [pfst_opair, psnd_opair]; exact Iff.rfl
  refine .inr ⟨σ, E, hσ.isFunc fun k hk => hsS _ (hσs' k hk), fun z hz => ((mem_sep).1 hz).1, fun x hx => ⟨fun hxA => ?_, ?_⟩⟩
  · obtain ⟨h, hh, hCC, hZ⟩ := hs x hxA
    obtain ⟨e, he, he'⟩ := exists_fn (R := fun n k => k ∈ (omega : V) ∧ app σ k = app h n) omega fun n hn => hσ' _ (hh.app_mem hn)
    refine ⟨e, he.isFunc fun n hn => (he' n hn).1, hCC.congr fun n hn => by rw [app_lam hn]; exact (he' n hn).2.symm, fun n hn => ?_⟩
    refine hE.2 ⟨⟨(he' n hn).1, ?_⟩, (he' n hn).2 ▸ hZ n hn⟩
    exact fins_mono (fun z hz => by
      obtain ⟨a, b, ha, hb, rfl⟩ := mem_prod.1 hz
      exact opair_mem_prod.2 ⟨mem_omega_subset hn a ha, hb⟩) _ ((hx.rst (mem_omega_subset hn)).mem_fins hn)
  · rintro ⟨e, he, hCC, hZ⟩
    obtain ⟨B, -, hB⟩ := exists_fn (R := fun n Z => Z ∈ app σ (app e n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T) omega fun n hn =>
      (hE.1 (hZ n hn)).2
    obtain ⟨t, ht, m, hm, h1⟩ := hCC B fun n hn => by rw [app_lam hn]; exact (hB n hn).1
    -- a common bound of two natural numbers
    have hb : ∀ n, n ∈ (omega : V) → ∃ p, p ∈ (omega : V) ∧ m ⊆ p ∧ n ⊆ p := fun n hn => by
      rcases (isOrd_of_mem_omega hn).mem_or_subset (isOrd_of_mem_omega hm) with h2 | h2
      · exact ⟨m, hm, Subset.refl m, (isOrd_of_mem_omega hm).1 _ h2⟩
      · exact ⟨n, hn, h2, Subset.refl n⟩
    have h2 : ∀ p, p ∈ (omega : V) → m ⊆ p → opair (rst x p) (rst t p) ∈ T := fun p hp hmp => (hB p hp).2 _ (h1 p hp hmp)
    refine hTA _ (mem_proj.2 ⟨hx, t, ht.isFunc fun k hk => ?_, fun n hn => ?_⟩)
    · obtain ⟨p, hp, hmp, hkp⟩ := hb _ (succ_mem_omega hk)
      have hkp' : k ∈ p := hkp k (by simp)
      obtain ⟨q, -, -, h3⟩ := hT.exists_of_mem (h2 p hp hmp)
      have h4 : q = p := h3.dom_eq.symm.trans (IsFunc.dom_eq (ht.rst (mem_omega_subset hp)))
      rw [← ht.app_rst (mem_omega_subset hp) hkp']
      exact h3.app_mem (h4 ▸ hkp')
    · obtain ⟨p, hp, hmp, hnp⟩ := hb n hn
      have h3 := hT.2 _ _ n (h2 p hp hmp) hn
      rwa [rst_rst hnp, rst_rst hnp] at h3

section

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

namespace Generic

/-- **The measures of a branch.** The ultrafilters that the restrictions of a branch `g` of `T` over `x` generate are countably complete as a
sequence, and each one contains a subset of the section of `T`. -/
theorem good_of_branch {T x g : G.Ext} {A κ l₀ l μ N j : V} (hP : ℙ.P ∈ Vs κ)
    (h : StrongEmb A κ l μ N j)
    (h' : StrongEmb T (G.chkEmb κ) (G.chkEmb l) (G.chkEmb μ) (G.sExt N) (G.liftS j (Vs μ)))
    (happ : ∀ a, a ∈ Vs μ → app (G.liftS j (Vs μ)) (G.val a) = G.val (app j a)) (hl : IsLim l) (hωl : omega ∈ l) (hl₀ : l₀ ∈ l)
    (hx : IsFunc x omega omega) (hg : IsFunc g omega (G.chkEmb l₀))
    (hT : ∀ n, n ∈ (omega : G.Ext) → opair (rst x n) (rst g n) ∈ T) :
    let E := G.chkEmb (lam (Vs l) (der j (Vs κ)))
    (∀ n, n ∈ (omega : G.Ext) → app E (rst g n) ∈ G.chkEmb (cms κ (Vs κ))) ∧ CC (lam omega fun n => app E (rst g n)) ∧
      ∀ n, n ∈ (omega : G.Ext) → ∃ Z, Z ∈ app E (rst g n) ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T := by
  intro E
  let i := G.chkEmb
  let J := G.liftS j (Vs μ)
  have hκO := h.lim.1
  have hμl := h.card.1.1
  have hJ : ∀ {x}, x ∈ Vs μ → app J (i x) = i (app j x) := fun hx => G.app_liftS_chkEmb h happ hx
  have hiμ : ∀ {x}, x ∈ Vs μ → i x ∈ Vs (i μ) := fun hx => G.chkEmb_mem_Vs hμl.1 hx
  have hsub : ∀ {Z}, Z ⊆ Vs κ → Z ∈ Vs μ := fun hZ => h.mem_of_subset hZ
  have hseq : ∀ {n Y s : V}, n ∈ (omega : V) → Y ∈ l → IsFunc s n Y → s ∈ Vs l := fun hn hY hs =>
    isTrans_mem_Vs hl hs.1 (prod_mem_Vs hl (ord_mem_Vs hl (hl.1.trans hn hωl)) (ord_mem_Vs hl hY))
  have hu : ∀ n, n ∈ (omega : V) → ∃ u, u ∈ Vs l ∧ IsFn u n ∧ rst g (i n) = i u := fun n hn => by
    obtain ⟨u, hu, h1⟩ := i.exists_fin_func hn (hg.rst (mem_omega_subset (i.mem_omega_iff.2 hn)))
    exact ⟨u, hseq hn hl₀ hu, hu.isFn, h1⟩
  have hE : ∀ {n u}, u ∈ Vs l → rst g (i n) = i u → app E (rst g (i n)) = i (der j (Vs κ) u) := fun {n u} hu h1 => by
    rw [h1, ← i.map_app, app_lam hu]
  have hnκ : ∀ {n}, n ∈ (omega : V) → n ∈ Vs κ := fun hn => ord_mem_Vs h.lim (h.omega_sub _ hn)
  refine ⟨fun n hn => ?_, fun B hB => ?_, fun n hn => ?_⟩
  · obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    obtain ⟨u, hu, -, h1⟩ := hu n hn'
    rw [hE hu h1]
    exact i.mem_iff.2 (mem_cms.2 (h.isCM_der (h.Vs_sub u hu)))
  · by_contra hcon
    have hBn : ∀ n u, n ∈ (omega : V) → u ∈ Vs l → rst g (i n) = i u → ∃ Z, Z ⊆ Vs κ ∧ u ∈ app j Z ∧ app B (i n) = i Z := fun n u hn hu h1 => by
      have h2 := hB (i n) (i.mem_omega_iff.2 hn)
      rw [app_lam (i.mem_omega_iff.2 hn), hE hu h1] at h2
      obtain ⟨Z, hZ, h3⟩ := i.mem_map.1 h2
      obtain ⟨h4, h5⟩ := mem_der.1 hZ
      exact ⟨Z, h4, h5, h3⟩
    obtain ⟨r, -, hr, hr'⟩ := exists_ranks (Y := i (Vs κ)) hcon
    have hsz : SizeLt (i (Vs κ)) (i μ) := by
      obtain ⟨β, hβ, h1⟩ := h.sizeLt_Vsκ
      exact ⟨i β, i.mem_iff.2 hβ, i.leC h1⟩
    have hrμ := hr (i μ) h'.card (hiμ h.Vsκ_mem) hsz
    refine not_descending_from (F := fun n => app (app J (app r n)) (rst g n)) (by prove_def) empty_mem_omega fun n hn _ => ?_
    obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    have hs' := succ_mem_omega hn'
    obtain ⟨u, hu1, hu2, hu3⟩ := hu n hn'
    obtain ⟨u', hu1', hu2', hu3'⟩ := hu _ hs'
    obtain ⟨Z, hZ, huZ, hBZ⟩ := hBn n u hn' hu1 hu3
    obtain ⟨Z', hZ', huZ', hBZ'⟩ := hBn _ u' hs' hu1' hu3'
    have hr1 := hrμ _ hn
    have hr2 := hrμ _ (succ_mem_omega hn)
    have h1 := (h'.emb.d0_iff h'.isTrans_Vs h'.trans (P := fun _ c => ∀ s, s ∈ c 0 → ∀ s', s' ∈ c 1 → IsFn s (c 2) → IsFn s' (c 3) →
      (∀ x, x ∈ s → x ∈ s') → app (c 4) s' ∈ app (c 5) s) (by prove_d0) ![i Z, i Z', i n, i (succ n), app r (succ (i n)), app r (i n)]
      (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
          exact ⟨hiμ (hsub hZ), hiμ (hsub hZ'), hiμ (h.mem_of_mem (hnκ hn')), hiμ (h.mem_of_mem (hnκ hs')), hr2, hr1, trivial⟩)).2
      (fun s hs s' hs' h2 h3 h4 => by
        change s ∈ i Z at hs
        change s' ∈ i Z' at hs'
        change IsFn s (i n) at h2
        change IsFn s' (i (succ n)) at h3
        rw [i.map_succ] at h3
        change app (app r (succ (i n))) s' ∈ app (app r (i n)) s
        exact hr' _ hn s s' (hBZ ▸ hs) (by rw [← i.map_succ, hBZ']; exact hs') (i.subset_iff.2 hZ _ hs) (i.subset_iff.2 hZ' _ hs') h2 h3 h4)
      (i u) (by change i u ∈ app J (i Z); rw [hJ (hsub hZ)]; exact i.mem_iff.2 huZ)
      (i u') (by change i u' ∈ app J (i Z'); rw [hJ (hsub hZ')]; exact i.mem_iff.2 huZ')
      (by change IsFn (i u) (app J (i n)); rw [hJ (h.mem_of_mem (hnκ hn')), h.app_eq_self (hnκ hn'), i.isFn_iff]; exact hu2)
      (by change IsFn (i u') (app J (i (succ n))); rw [hJ (h.mem_of_mem (hnκ hs')), h.app_eq_self (hnκ hs'), i.isFn_iff]; exact hu2')
      (by rw [← hu3, ← hu3', i.map_succ]; exact rst_mono fun z hz => mem_succ.2 (.inl hz))
    change app (app J (app r (succ (i n)))) (i u') ∈ app (app J (app r (i n))) (i u) at h1
    rwa [← hu3, ← hu3', i.map_succ] at h1
  · obtain ⟨n, hn', rfl⟩ := i.exists_omega hn
    obtain ⟨u, hu1, hu2, hu3⟩ := hu n hn'
    obtain ⟨s, hs, hs'⟩ := i.exists_fin_func (Y := omega) hn' (by rw [i.map_omega]; exact hx.rst (mem_omega_subset hn))
    have hωκ : omega ∈ κ := h.omega_mem
    have hsκ : s ∈ Vs κ := isTrans_mem_Vs h.lim hs.1 (prod_mem_Vs h.lim (hnκ hn') (ord_mem_Vs h.lim hωκ))
    obtain ⟨Q, hQ', hQ⟩ := G.exists_decides_mem T
    have hQd : ∀ {n : ℕ} {f g : (Fin n → V) → V}, DT f → DT g → DP fun c => Q (f c) (g c) := fun hf hg => DP.comp₂ hQ' hf hg
    let F : V := lam ℙ.P fun p => sep (Vs κ) fun c => Q p (opair s c)
    have hFp : ∀ {p}, p ∈ ℙ.P → app F p = sep (Vs κ) fun c => Q p (opair s c) := fun hp => app_lam hp
    have hF : F ∈ Vs μ := isTrans_mem_Vs hμl (((isFn_lam _).isFunc fun p hp => by
      rw [app_lam hp]; exact mem_power.2 fun c hc => ((mem_sep).1 hc).1).1) (prod_mem_Vs hμl (h.mem_of_mem hP) (power_mem_Vs hμl h.Vsκ_mem))
    have hgen : G.gen ∈ Vs (i κ) := isTrans_mem_Vs (i.isLim_iff.2 h.lim) (fun y hy => by
      obtain ⟨p, hp, rfl⟩ := G.mem_gen.1 hy; exact i.mem_iff.2 (G.mem_P hp)) (G.chkEmb_mem_Vs hκO hP)
    have hTκ : T ∩ Vs (i κ) ∈ Vs (i μ) := h'.mem_of_subset fun z hz => (mem_inter.1 hz).2
    have huT : opair (i s) (i u) ∈ app J (T ∩ Vs (i κ)) := by
      have h1 : opair (i s) (i u) ∈ T ∩ Vs (i l) := mem_inter.2 ⟨by rw [← hs', ← hu3]; exact hT _ hn, by
        rw [← i.map_opair]; exact G.chkEmb_mem_Vs hl.1 (opair_mem_Vs hl (hseq hn' hωl hs) hu1)⟩
      rw [← h'.agree] at h1; exact (mem_inter.1 h1).1
    obtain ⟨p, hp, h1⟩ := (h'.emb.d0_iff h'.isTrans_Vs h'.trans (P := fun _ c => ∀ x, x ∈ c 0 → opair (c 1) x ∈ c 2 → ∃ p, p ∈ c 3 ∧ x ∈ app (c 4) p)
      (by prove_d0) ![i (Vs κ), i s, T ∩ Vs (i κ), G.gen, i F]
      (by simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
          exact ⟨hiμ h.Vsκ_mem, hiμ (h.mem_of_mem hsκ), hTκ, h'.mem_of_mem hgen, hiμ hF, trivial⟩)).2 (fun x hx h1 => by
        obtain ⟨c, hc, rfl⟩ := i.mem_map.1 hx
        change opair (i s) (i c) ∈ T ∩ Vs (i κ) at h1
        rw [← i.map_opair] at h1
        obtain ⟨p, hp, h2⟩ := (hQ _).2 (mem_inter.1 h1).1
        refine ⟨i p, G.mem_gen.2 ⟨p, hp, rfl⟩, ?_⟩
        change i c ∈ app (i F) (i p)
        rw [← i.map_app, i.mem_iff, hFp (G.mem_P hp)]
        exact (mem_sep).2 ⟨hc, h2⟩)
      (i u) (by change i u ∈ app J (i (Vs κ)); rw [hJ h.Vsκ_mem]; exact i.mem_iff.2 (h.Vs_sub u hu1))
      (by change opair (app J (i s)) (i u) ∈ app J _; rw [hJ (h.mem_of_mem hsκ), h.app_eq_self hsκ]; exact huT)
    change p ∈ app J G.gen at hp
    change i u ∈ app (app J (i F)) p at h1
    rw [h'.app_eq_self hgen] at hp
    obtain ⟨p, hp', rfl⟩ := G.mem_gen.1 hp
    have hpP := G.mem_P hp'
    have hpκ := SetModel.isTrans_Vs hκO _ hP p hpP
    have := h.isZT
    have h2 := (h.emb.map_app h.isTrans_Vs h.trans hF (h.mem_of_mem hpκ)).2
    rw [h.app_eq_self hpκ] at h2
    rw [hJ hF, show G.val (chk p) = i p from rfl, ← i.map_app, i.mem_iff, ← h2] at h1
    refine ⟨i (app F p), ?_, fun t ht => ?_⟩
    · rw [hE hu1 hu3]
      exact i.mem_iff.2 (mem_der.2 ⟨fun c hc => by rw [hFp hpP] at hc; exact ((mem_sep).1 hc).1, h1⟩)
    · obtain ⟨c, hc, rfl⟩ := i.mem_map.1 ht
      rw [hFp hpP] at hc
      rw [hs', ← i.map_opair]
      exact (hQ _).1 ⟨p, hp', ((mem_sep).1 hc).2⟩

/-- **A universally Baire set of a small extension from countably many measures of the ground model.** -/
theorem exists_measures {δ α : V} (hδ : HasStrongEmb δ) (hP : ℙ.P ∈ Vs δ) (hR : ℙ.R ∈ Vs δ) {A : G.Ext} (hA : IsUB A) (hα : α ∈ δ) :
    ∃ κ, α ∈ κ ∧ ℙ.P ∈ Vs κ ∧ IsLim κ ∧ ((∀ x, x ∉ A) ∨ ∃ σ E : G.Ext, IsFunc σ omega (G.chkEmb (cms κ (Vs κ))) ∧
      E ⊆ prod omega (fins (prod omega omega)) ∧ ∀ x, IsFunc x omega omega → (x ∈ A ↔ ∃ e, IsFunc e omega omega ∧
        CC (lam omega fun n => app σ (app e n)) ∧ ∀ n, n ∈ (omega : G.Ext) → opair (app e n) (rst x n) ∈ E)) := by
  let i := G.chkEmb
  have hlδ : IsLim δ := hδ.1.1.1
  have hδO := hlδ.1
  obtain ⟨T, hT, hTA, hsys⟩ := exists_countable_system (G.hasStrongEmb_chk hδ hP hR) hA
  obtain ⟨κ, hκ, hακ, hPκ, hRκ, -, hemb⟩ := G.exists_strongEmb hδ hP hR T hα
  obtain ⟨μ₀, N₀, j₀, A₀, h₀, -⟩ := hemb ∅ (empty_mem_lim hlδ)
  refine ⟨κ, hακ, hPκ, h₀.lim, ?_⟩
  let S : V := cms κ (Vs κ)
  have hSV : S ∈ Vs δ := isTrans_mem_Vs hlδ (fun U hU => ((mem_sep).1 hU).1) (power_mem_Vs hlδ (power_mem_Vs hlδ (Vs_mem_Vs hlδ hκ)))
  let Good : G.Ext → G.Ext → Prop := fun x h => CC h ∧ ∀ n, n ∈ (omega : G.Ext) → ∃ Z, Z ∈ app h n ∧ ∀ t, t ∈ Z → opair (rst x n) t ∈ T
  obtain ⟨s, hsS, hsω, hs⟩ := hsys (i S) Good (by prove_def) (G.chkEmb_mem_Vs hδO hSV) fun l' hl' => by
    obtain ⟨l₀, hl₀, rfl⟩ := i.mem_map.1 hl'
    obtain ⟨l, hl, hl₁, hlr⟩ := hδ.exists_isReg (hδO.union_mem hl₀ hκ)
    have hlO := hδO.mem hl
    have h1 : l₀ ∈ l := (hδO.mem hl₀).mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inl hz)) hl₁
    have h2 : κ ∈ l := h₀.lim.1.mem_of_subset_of_mem hlO (fun z hz => mem_union.2 (.inr hz)) hl₁
    obtain ⟨μ, N, j, A', h, h', happ⟩ := hemb l hl
    refine ⟨i (lam (Vs l) (der j (Vs κ))), fun x g hx hg hbr => ?_⟩
    obtain ⟨h3, h4, h5⟩ := G.good_of_branch hPκ h h' happ hlr.1 (hlO.trans h₀.omega_mem h2) h1 hx hg hbr
    exact ⟨h3, h4, fun n hn => by rw [app_lam hn]; exact h5 n hn⟩
  exact exists_subsequences hT hTA hsS hsω hs

end Generic

end

end ZFC

end SetModel
