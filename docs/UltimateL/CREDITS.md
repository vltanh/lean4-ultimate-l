# Credits

How this formalization was made, from the run log and the session transcript.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and for a library of the project's own for forcing and models of set theory.
- Formalization: Claude Code 2.1.354 and 2.1.358, in the VS Code extension, in two sessions. The model of the main sessions and of the sub-agents was Claude Opus 5.6 (`claude-opus-5-6`).
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill, commit `768ec76`.
- Review: no person has reviewed the statements or the proofs. Sub-agents other than the writer (Claude Opus 5.6) checked the mathematics of the paper, the statements, the proofs, the findings and the account of the literature.

## First formalization (2026-12-23)

How it was made:

- The main session read the TeX source, made the inventory of its claims and citations, and chose the setting: countable models of first-order ZFC, with generic filters over them, in a library that depends on Mathlib only.
- Two sub-agents refereed the mathematics of Sections 2 and 3 on paper before the proofs were written. Most of the errors and gaps in the report's Section 3, with their repairs, come from these two reports.
- The main session wrote the library of set theory, which is the package [lean4-set-model](https://github.com/formal-set-theory/lean4-set-model): definability with its tactics, ordinals, cardinals, recursion, reflection, measures, forcing and generic extensions, stationary towers, and universally Baire sets.
- The main session wrote the statements and proofs of the paper's results, the four assumed results, the Challenge and the Solution.
- One sub-agent compared the statement of Theorem 2.1 with the paper, and one the statements of Section 3 and the assumed results with the paper and its sources.
- Two sub-agents compared the proofs with the paper's arguments. After their reports, the last step of Theorem 2.1 was rewritten to follow the paper, Lemma 2.17 was stated as in the paper, and the docstrings name each departure.
- The main session searched the literature and wrote the report. One sub-agent checked the findings, the departures and the README. It found that some departures were called necessary that are choices of representation.
- One sub-agent checked the literature, the open directions and the simpler proofs. It found a counterexample to the first simpler proof as sketched, with its repair, and the announcements that conflict with the paper. One more checked ideas for further work, and found the short proof of Corollary 3.8 in the report's Section 11.
- The main session ran the build, the audit, the route check, the linters and Comparator on the final commits.

Figures, from the start (2026-12-23 07:25 PST) to the commit that completes [`REPORT.md`](REPORT.md) (2026-12-23 12:31 PST):

| | |
| --- | --- |
| Elapsed time | 5.1 h |
| Sub-agents | 9, at most 3 at once |
| Working time of the sub-agents, summed | 1.8 h |
| Tool calls | 439 by sub-agents, 647 by the main session |
| Tokens of the sub-agents | 0.59M output, 3.43M input, 28M cache reads |
| Tokens of the main session | 1.69M output, 4.94M input, 109M cache reads |
| Model calls | Claude Opus 5.6: 648 |

The figures come from the transcript of the session (`session_stats.py` of the skill). They leave out what came after that commit: these credits, the metadata of the submission and the last checks.

## Steel's Corollary 4.6 (2026-12-23)

The-Anh Vu-Le asked whether the assumed results can be proved. The main session designed the argument on paper and wrote the proof: strong embeddings from a Woodin cardinal and their lifts to
small extensions, the closure of the generic ultrapower under countable sequences, countable systems for universally Baire sets, and the transfer of measures along the generic embedding. One sub-agent compared the
statement and the proof with Steel's text, and the documents with the Lean code.

Figures, from the request (2026-12-23 13:37 PST) to the commit that proves Tower Sealing without assumptions (2026-12-23 14:55 PST), without the review:

| | |
| --- | --- |
| Elapsed time | 1.3 h |
| Tool calls | 161 |
| Tokens | 0.47M output, 1.47M input, 32M cache reads |
| Model calls | Claude Opus 5.6: 129 |

## The filter `H` of Theorem 3.7 (2026-12-23)

The main session proved that the extension by the countable tower and some extension by the Levy collapse have the same reals and the same universally Baire sets. It wrote the well-foundedness of
the ultrapower at a Woodin cardinal, the restriction of the tower to smaller towers, quotients of forcing notions, the absorption of small extensions by collapses, Larson's construction of `H`, and the
Martin–Solovay trees of countable systems of measures. One sub-agent compared the statement and the proof with the texts of Larson and Steel.

Figures, from the commit before the work (2026-12-23 15:21 PST) to the commit that removes the hypothesis from Theorem 3.7 (2026-12-23 16:04 PST), without the review:

| | |
| --- | --- |
| Elapsed time | 0.7 h |
| Tool calls | 100 |
| Tokens | 0.30M output, 0.87M input, 19M cache reads |
| Model calls | Claude Opus 5.6: 83 |

## Woodin's Weak Sealing Theorem (2026-12-23)

The main session found a proof of the theorem from Tower Sealing, without derived models or determinacy, and wrote it in Lean: codes for the elements of `L(ℝ, Γ^∞)` and the least counterexample, the reduction of the
universally Baire property to the spaces of filters on collapses below a supercompact cardinal, the stationary sets of countable sets over which a filter is generic, the images of projections of trees under the generic embedding, and
the comparison of `V[J]` with extensions by the Levy collapse that extend a given filter. One sub-agent compared the statement and the proof with Woodin's text, and the documents with the Lean code.

Figures, from the commit before the work (2026-12-23 16:11 PST) to the commit that removes the hypothesis from the corollaries (2026-12-23 16:40 PST), without the review:

| | |
| --- | --- |
| Elapsed time | 0.5 h |
| Tool calls | 86 |
| Tokens | 0.20M output, 0.60M input, 16M cache reads |
| Model calls | Claude Opus 5.6: 68 |

## Woodin's Remark 4.4 (2026-12-23 to 2026-12-26)

The-Anh Vu-Le asked for a proof of the last assumed result, looked for the literature on the reflection theorem, and decided to carry out the full plan when a search for a shorter one gave nothing.

- The main session wrote the plan, and the first part of the proof: Martin's theorem, the Martin–Steel theorem below a Woodin cardinal, the determinacy and the closure of the universally Baire sets, the Wadge order and the cone theorem.
- A sub-agent checked the first written proof of the reflection theorem and found it repairable, not correct as written. It also found the case that a shorter route by Tower Sealing does not cover.
- Sub-agents wrote detailed plans for the parts of the rest: the coding lemma and Kunen's theorem, partition cardinals and homogeneous trees, HOD and its measures, and the reflection theorem. The main session read them and fixed the statements that the parts share.
- Sub-agents wrote the Lean proofs from these plans, and corrected the plans where a statement was false or a step was missing. The main session assigned the parts, built and audited them together, and composed the final theorem.
- One sub-agent that had not worked on the proofs compared the definitions of the Challenge with Woodin's notes and the paper, for the statements without the hypothesis.

Figures, from the commit before the work (2026-12-23 16:52 PST) to the commit that removes the hypothesis from the corollaries (2026-12-26 07:24 PST):

| | |
| --- | --- |
| Elapsed time | 62.5 h, of which 53.5 h were two pauses: a night, and the time until a usage limit was reset |
| Sub-agents | 28, at most 14 at once |
| Working time of the sub-agents, summed, without the pauses | 30.4 h |
| Tool calls | 4,580 by sub-agents, 842 by the main sessions |
| Tokens of the sub-agents | 9.07M output, 36.4M input, 594M cache reads |
| Tokens of the main sessions | 2.37M output, 6.82M input, 125M cache reads |
| Model calls | Claude Opus 5.6: 3,546; Claude Haiku 5.5: 2 |

## Packages for the cited works (2026-12-26)

The-Anh Vu-Le asked that a project use the formalizations of the works that its source cites, and that no project depend on the formalization of a later work. The main session:

- moved the definitions of Woodin's notes and the proof for Remark 4.4 to [lean4-woodin2019](https://github.com/formal-set-theory/lean4-woodin2019), the formalization of the notes, and required that package;
- replaced the proof of the Weak Sealing Theorem from Tower Sealing by the theorem of that package, whose proof uses Steel's derived model theorem;
- took Steel's Corollary 5.6(2) from [lean4-steel2009](https://github.com/formal-set-theory/lean4-steel2009);
- wrote [`UltimateL/WoodinNotes.lean`](../../UltimateL/WoodinNotes.lean), with the theorems of the notes that follow from Theorem 3.4.

No independent agent compared the documents and the new module with the paper and the notes after this round. The work was done together with the corresponding change of lean4-woodin2019, whose credits have the figures up to 22:05 PST. The figures below are for the main session after that time, for both projects.

| | |
| --- | --- |
| Elapsed time, from 22:05 to 22:23 PST | 0.3 h |
| Tool calls | 103 |
| Tokens | 0.10M output, 0.69M input, 15M cache reads |
| Model calls | Claude Opus 5.6: 69 |
