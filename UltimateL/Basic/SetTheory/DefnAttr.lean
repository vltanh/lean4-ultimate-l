module

public import Mathlib.Tactic.Common
public import Lean.LabelAttribute

/-! # The attribute `defn`

Lemmas tagged `defn` are the rules of the tactic `prove_def`, which proves that predicates and functions
over a model of set theory are definable. -/

public section

/-- Rules of the tactic `prove_def`. -/
register_label_attr defn
