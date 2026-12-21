# Limits to (Machine) Learning: a Lean 4 verification of the proofs

This repository contains a formal verification, in the [Lean 4](https://lean-lang.org) theorem prover
and its [Mathlib](https://github.com/leanprover-community/mathlib4) library, of the proofs in

> Zhimin Chen, Bryan Kelly and Semyon Malamud, *Limits to (Machine) Learning*, working paper,
> version of December 2026.

Every numbered result of the paper has a Lean proof: 44 results (Theorems, Propositions, Lemmas,
Corollaries and Examples), 6 in the main text and 38 in the Appendix and Online Appendix. The
paper's numbered assumptions enter the Lean statements as hypotheses.

Twenty-four results are proved from Lean and Mathlib alone. Twenty also use one of three standard
textbook theorems that Mathlib does not contain (the *named inputs*): the martingale central limit
theorem of Hall and Heyde (1980, Corollary 3.1), used by 18 results; the Efron–Stein inequality
(Boucheron, Lugosi and Massart, 2013, Theorem 3.1), used by Proposition G.1; and the universal
approximation theorem of Hornik (1991, Theorem 1), used by Proposition L.1. Each named input is a
Lean proposition in `LimitsToLearning/Assumed.lean`, stated with its citation, and a theorem that
needs it takes it as an explicit hypothesis. None is a Lean axiom.

## Documents

- [`doc/note.pdf`](doc/note.pdf): a short note on the package, how to check it and how to follow
  the Lean proof of a printed result.
- [`doc/ledger.pdf`](doc/ledger.pdf): the statement ledger. For each of the 44 results it quotes the
  printed statement beside the Lean statement, written in the paper's notation.

## Checking the proofs

Requirements: Git, curl, [elan](https://github.com/leanprover/elan) (the Lean version manager) and Python 3.7 or later.
From the root of the repository:

```
lake exe cache get
lake build
python scripts/check.py
```

The first command downloads the compiled Mathlib for the pinned revision; the second builds the
formalization (about 42 minutes on a 32-thread machine with 64 GB of RAM; the checker then
takes about 4 minutes). The script `scripts/check.py` prints `CHECK PASSED` only if

1. the build succeeds with no error;
2. no Lean source contains `sorry`, `admit` or `axiom` outside comments and docstrings;
3. every theorem listed in `results.csv` exists and depends only on Lean's three standard axioms
   (`propext`, `Classical.choice`, `Quot.sound`), as reported by `#print axioms` (`AxiomCheck.lean`);
4. each theorem assumes exactly the named inputs listed for it in `results.csv`, and its proof uses each of them;
5. the declarations of the `LimitsToLearning` namespace whose names start with `paper_` are exactly
   the theorems of `results.csv`.

Versions: Lean `v4.37.0` (`lean-toolchain`), Mathlib `v4.37.0`, revision
`b19a33db3379b26e9dd8e640ee93c4f0548fca0a` (`lake-manifest.json`).

## Layout

| Path | Contents |
|---|---|
| `LimitsToLearning/` | the formalization (one module per topic); public theorems are named `paper_*` |
| `LimitsToLearning/Assumed.lean` | the three named inputs |
| `Tools/` | the `#named_inputs` command used by the checker to list each theorem's named inputs |
| `results.csv` | printed result, part, Lean theorem and named input, one row per public theorem |
| `AxiomCheck.lean` | `#print axioms` for every public theorem |
| `scripts/check.py` | the checker described above |
| `doc/` | the note and the statement ledger (LaTeX sources and PDFs) |

## Results

| Printed result | Part | Lean theorem | Named input |
|---|---|---|---|
| Proposition 1 |  | `LimitsToLearning.paper_dec` |  |
| Theorem 1 | (a) | `LimitsToLearning.paper_llg1_case_a` |  |
|  | (b) | `LimitsToLearning.paper_llg1_case_b` |  |
| Theorem 2 | (a)(i) | `LimitsToLearning.paper_thm_robust_llg_case_a_i` |  |
|  | (a)(ii) | `LimitsToLearning.paper_thm_robust_llg_case_a_ii` |  |
|  | (b)(i) | `LimitsToLearning.paper_thm_robust_llg_case_b_i` |  |
|  | (b)(ii) | `LimitsToLearning.paper_thm_robust_llg_case_b_ii` |  |
| Proposition 2 |  | `LimitsToLearning.paper_param_learning` |  |
| Proposition 3 |  | `LimitsToLearning.paper_gap` |  |
| Proposition 4 |  | `LimitsToLearning.paper_prop_excess` |  |
| Lemma A.1 |  | `LimitsToLearning.paper_lem_ridge_primitive_conditions` |  |
| Lemma B.1 |  | `LimitsToLearning.paper_lem_robust_pieces` |  |
| Proposition C.1 |  | `LimitsToLearning.paper_prop_eval_only_flips` |  |
| Proposition C.2 |  | `LimitsToLearning.paper_prop_flip_mds` |  |
| Lemma E.1 | (E.2) | `LimitsToLearning.paper_lem_quad` |  |
|  | (E.3) | `LimitsToLearning.paper_lem_quad_conv` |  |
| Lemma E.2 |  | `LimitsToLearning.paper_ext_sriniv` | Hall–Heyde |
| Lemma E.3 |  | `LimitsToLearning.paper_ext_sriniv_multivar` | Hall–Heyde |
| Lemma F.1 |  | `LimitsToLearning.paper_lem_kappa_identity` |  |
| Proposition F.1 | (i) | `LimitsToLearning.paper_prop_kappa_i` |  |
|  | (ii) | `LimitsToLearning.paper_prop_kappa_ii` |  |
|  | (iii) | `LimitsToLearning.paper_prop_kappa_iii` |  |
| Example F.1 |  | `LimitsToLearning.paper_ex_kappa_fixed` |  |
| Theorem G.1 | (G.2) | `LimitsToLearning.paper_thm_feedback_identity` |  |
|  | (i) | `LimitsToLearning.paper_thm_feedback_i` |  |
|  | (ii) | `LimitsToLearning.paper_thm_feedback_ii` |  |
|  | last sentence | `LimitsToLearning.paper_thm_feedback_strict` |  |
| Proposition G.1 | bounds | `LimitsToLearning.paper_prop_stability` | Efron–Stein |
|  | mean | `LimitsToLearning.paper_prop_stability_mean` |  |
|  | variance | `LimitsToLearning.paper_prop_stability_var` | Efron–Stein |
|  | in particular, o_p(1) | `LimitsToLearning.paper_prop_stability_littleOP` | Efron–Stein |
|  | in particular, Theorem G.1 | `LimitsToLearning.paper_prop_stability_feedback` | Efron–Stein |
| Theorem G.2 | (G.5) | `LimitsToLearning.paper_thm_lowrank_feedback` |  |
|  | (i) | `LimitsToLearning.paper_thm_lowrank_feedback_i` |  |
|  | (ii) | `LimitsToLearning.paper_thm_lowrank_feedback_ii` |  |
| Theorem G.3 | τ̄_J → 0 | `LimitsToLearning.paper_thm_general_feedback_tau` |  |
|  | (G.7) | `LimitsToLearning.paper_thm_general_feedback_xi` |  |
|  | (i) | `LimitsToLearning.paper_thm_general_feedback_i` |  |
|  | (ii) | `LimitsToLearning.paper_thm_general_feedback_ii` |  |
| Theorem G.4 | (G.8)–(G.10) | `LimitsToLearning.paper_thm_rf_feedback` |  |
|  | (G.11) | `LimitsToLearning.paper_eq_rf_dK` |  |
| Proposition G.2 | comparison with f̂_⊥ | `LimitsToLearning.paper_prop_feedback_clt` |  |
|  | in particular, Lemma I.1 | `LimitsToLearning.paper_prop_feedback_clt_mse` | Hall–Heyde |
| Proposition G.3 | comparison with f̂_⊥ | `LimitsToLearning.paper_prop_feedback_clt_tc` |  |
|  | in particular, Lemma I.1 | `LimitsToLearning.paper_prop_feedback_clt_tc_mse` | Hall–Heyde |
| Lemma G.1 |  | `LimitsToLearning.Gauss.paper_lem_gauss_interp` |  |
| Theorem G.5 |  | `LimitsToLearning.paper_thm_rf_clt` | Hall–Heyde |
| Proposition G.4 | pointwise | `LimitsToLearning.paper_prop_rf_coupling` |  |
|  | almost everywhere | `LimitsToLearning.paper_prop_rf_coupling_ae` |  |
| Lemma G.2 |  | `LimitsToLearning.paper_lem_feedback_perturbation` |  |
| Lemma G.3 | rate (G.15) | `LimitsToLearning.paper_lem_penalty_feedback_rate` |  |
|  | (i), Theorem 1(b) | `LimitsToLearning.paper_lem_penalty_feedback_i` |  |
|  | (i), Theorem 2(b) | `LimitsToLearning.paper_lem_penalty_feedback_i_robust` |  |
|  | (ii), Assumption 8 | `LimitsToLearning.paper_lem_penalty_feedback_ii_lowrank` | Hall–Heyde |
|  | (ii), Assumption 9 | `LimitsToLearning.paper_lem_penalty_feedback_ii_tc` | Hall–Heyde |
| Lemma G.4 |  | `LimitsToLearning.paper_lem_penalty_rf` | Hall–Heyde |
| Theorem I.1 | (a) | `LimitsToLearning.paper_main_th_main_text_case_a` | Hall–Heyde |
|  | (b), Assumption 8 | `LimitsToLearning.paper_main_th_main_text_case_b_lowrank` | Hall–Heyde |
|  | (b), Assumption 9 | `LimitsToLearning.paper_main_th_main_text_case_b_tc` | Hall–Heyde |
|  | (c) | `LimitsToLearning.paper_main_th_main_text_case_c` | Hall–Heyde |
| Lemma I.1 |  | `LimitsToLearning.paper_lem_MSE_CLT` | Hall–Heyde |
| Theorem I.2 |  | `LimitsToLearning.paper_main_th_r` | Hall–Heyde |
| Proposition I.1 |  | `LimitsToLearning.paper_super_short_estim` |  |
| Theorem I.3 |  | `LimitsToLearning.paper_thm_ntk_clt_app` | Hall–Heyde |
| Theorem J.1 | (i) | `LimitsToLearning.paper_thm_garch_inference_i` | Hall–Heyde |
|  | (ii) | `LimitsToLearning.paper_thm_garch_inference_ii` | Hall–Heyde |
| Proposition K.1 |  | `LimitsToLearning.paper_prop_merged` | Hall–Heyde |
| Proposition K.2 | (i) | `LimitsToLearning.paper_prop_merged_app_case_i` | Hall–Heyde |
|  | (ii) | `LimitsToLearning.paper_prop_merged_app_case_ii` | Hall–Heyde |
| Corollary K.1 |  | `LimitsToLearning.paper_cor_merged_feasible` | Hall–Heyde |
| Lemma K.1 | (K.15) | `LimitsToLearning.paper_lem_merged_pivotal_a` |  |
|  | consequence, Proposition K.2(i) | `LimitsToLearning.paper_lem_merged_pivotal_b` | Hall–Heyde |
|  | consequence, Proposition K.2(ii) | `LimitsToLearning.paper_lem_merged_pivotal_case_ii` | Hall–Heyde |
| Corollary K.2 | Proposition K.2(i) | `LimitsToLearning.paper_cor_merged_ensemble` | Hall–Heyde |
|  | Proposition K.2(ii) | `LimitsToLearning.paper_cor_merged_ensemble_case_ii` | Hall–Heyde |
| Proposition L.1 | (i), tanh | `LimitsToLearning.paper_prop_history_i_tanh` |  |
|  | (i), ReLU | `LimitsToLearning.paper_prop_history_i_relu` |  |
|  | (ii) | `LimitsToLearning.paper_prop_history_ii` |  |
|  | (iii) | `LimitsToLearning.paper_prop_history_iii` |  |
|  | (iv) | `LimitsToLearning.paper_prop_history_iv` | Hornik |
|  | (v) | `LimitsToLearning.paper_prop_history_v` | Hornik |
| Theorem M.1 | (i) | `LimitsToLearning.paper_thm_ntk_llg_i` |  |
|  | (ii), Theorem 2(i) | `LimitsToLearning.paper_thm_ntk_llg_ii_i` |  |
|  | (ii), Theorem 2(ii) | `LimitsToLearning.paper_thm_ntk_llg_ii_ii` |  |
| Theorem M.2 |  | `LimitsToLearning.paper_thm_ntk_clt_main` | Hall–Heyde |
| Proposition N.1 | (i) | `LimitsToLearning.paper_prop_expanding_i` |  |
|  | (ii) | `LimitsToLearning.paper_prop_expanding_ii` |  |
|  | (iii), Theorem 2(i) | `LimitsToLearning.paper_prop_expanding_iii_i` |  |
|  | (iii), Theorem 2(ii) | `LimitsToLearning.paper_prop_expanding_iii_ii` |  |

## Related

Implementation code for the paper (Python package): [CKM_LLG](https://github.com/czm319319/CKM_LLG).

## Citation

Please cite the paper:

```
@unpublished{ChenKellyMalamud2026,
  author = {Chen, Zhimin and Kelly, Bryan and Malamud, Semyon},
  title  = {Limits to (Machine) Learning},
  note   = {Working paper, version of December 2026},
  year   = {2026}
}
```

## License

Apache License 2.0; see [`LICENSE`](LICENSE).
