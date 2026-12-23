module

public import OFT.Comparisons
public import OFT.Clear
public import OFT.Rates
public import OFT.Recorded
public import OFT.Examples
public import OFT.Counted
public import OFT.LemmaFour

/-!
# Online Flow Time with Finite Lists of Processing Times

The order of the mathematical argument is given in the paper. This root
imports both proof branches, the model bridges, and the appendix.

* `OFT.T1` and `OFT.uniform_T1` give the joint bound.
* `OFT.T2`, `OFT.T2_any_ties` and `OFT.Padded.ESA_uniform` treat operations.
* `OFT.T3` and `OFT.T3_disjoint` treat list families.
* `OFT.T4`, `OFT.T4_shared` and `OFT.T4_no_estimate` distinguish the estimates.
* `OFT.T5_small`, `OFT.T5_equal` and `OFT.T5_disjoint` are the sharp cases.
* `OFT.T6` and `OFT.Pair.T6_known` concern deterministic policies only.

Use `lake env lean Verify.lean` after a build to print the principal
statements and their axiom dependencies.
-/
