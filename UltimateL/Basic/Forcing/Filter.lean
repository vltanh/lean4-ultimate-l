module

public import UltimateL.Basic.Forcing.Evaluate

/-!
# The generic filter as an element of the extension

`G.gen` is the generic filter, as an element of the generic extension; `genN P` is its canonical name. More generally, for a
set `τ` of pairs of `V`, the set of the `x` with `⟨x, p⟩ ∈ τ` for some `p ∈ G` is in the extension (`Generic.sel`).
-/

@[expose] public section

namespace SetModel

universe u v

variable {V : Type u} [L.Structure V] [IsZFC V] {n : ℕ}

/-- A name for the set of the `x` with `⟨x, p⟩ ∈ τ` for some `p` in the generic filter. -/
noncomputable def selN (τ : V) : V :=
  nm (repl (sep τ fun z => ∃ a, ∃ b, z = opair a b) fun z => opair (chk (pfst z)) (psnd z))

@[defn] protected theorem DT.selN {f : (Fin n → V) → V} (hf : DT f) : DT fun c => selN (f c) := by
  unfold SetModel.selN; prove_def

/-- The canonical name of the generic filter. -/
noncomputable def genN (P : V) : V := selN (repl P fun p => opair p p)

@[defn] protected theorem DT.genN {f : (Fin n → V) → V} (hf : DT f) : DT fun c => genN (f c) := by
  unfold SetModel.genN; prove_def

namespace Generic

variable {ℙ : ForcingNotion V} (G : Generic ℙ)

/-- The set of the `x` with `⟨x, p⟩ ∈ τ` for some `p ∈ G`. -/
noncomputable def sel (τ : V) : G.Ext := G.val (selN τ)

theorem mem_sel {τ : V} {y : G.Ext} : y ∈ G.sel τ ↔ ∃ x p, opair x p ∈ τ ∧ p ∈ G ∧ y = G.val (chk x) := by
  rw [sel, selN, G.mem_val]
  constructor
  · rintro ⟨c, s, h, hs, rfl⟩
    obtain ⟨hsP, h⟩ := NE_nm.1 h
    obtain ⟨z, hz, h⟩ := (mem_repl).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    obtain ⟨hz, a, b, rfl⟩ := (mem_sep).1 hz
    rw [psnd_opair] at hs
    exact ⟨a, b, hz, hs, by rw [pfst_opair]⟩
  · rintro ⟨x, p, h, hp, rfl⟩
    exact ⟨chk x, p, NE_nm.2 ⟨G.mem_P hp, (mem_repl).2 ⟨_, (mem_sep).2 ⟨h, x, p, rfl⟩, by simp⟩⟩, hp, rfl⟩

/-- The generic filter, as an element of the extension. -/
noncomputable def gen : G.Ext := G.val (genN ℙ.P)

theorem mem_gen {y : G.Ext} : y ∈ G.gen ↔ ∃ p, p ∈ G ∧ y = G.val (chk p) := by
  rw [gen, genN, show G.val (selN _) = G.sel _ from rfl, mem_sel]
  constructor
  · rintro ⟨x, p, h, hp, rfl⟩
    obtain ⟨q, -, h⟩ := (mem_repl).1 h
    obtain ⟨rfl, rfl⟩ := opair_inj.1 h
    exact ⟨_, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, p, (mem_repl).2 ⟨p, G.mem_P hp, rfl⟩, hp, rfl⟩

@[simp] theorem chk_mem_gen {p : V} : G.val (chk p) ∈ G.gen ↔ p ∈ G := by
  rw [mem_gen]
  exact ⟨fun ⟨q, hq, h⟩ => G.val_chk_inj.1 h ▸ hq, fun h => ⟨p, h, rfl⟩⟩

end Generic

end SetModel
