# Erdős 489. Mean squared gaps in a thin divisor sieve

Let $A$ be a set of natural numbers. Assume that the number of positive elements of $A$ up to $x$ satisfies
$$
|A \cap [1,x]| = o(\sqrt{x}) \qquad (x \to \infty).
$$
Suppose infinitely many positive integers survive the sieve, meaning that no element of $A$ divides them. List these survivors in increasing order as $b_0,b_1,\ldots$. Then
$$
\frac{1}{x}\sum_{b_i < x}(b_{i+1}-b_i)^2
$$
has a finite limit as the positive integer cutoff $x$ tends to infinity.

The divisor-pair strategy is due to Colin Snyder and GPT-5.6. The count is over positive survivors strictly below the cutoff and includes the gap to the next survivor. The proof uses a bounded gcd, a fractional coordinate and a separable majorant to control the tail.

## Verification

[Question.lean](Question.lean) states the comparison target using only Mathlib. The statement has a deliberate proof hole. [Answer.lean](Answer.lean) proves `StatementReview.solve489` via [Solution.lean](Solution.lean). The proof uses definitions from [Challenge.lean](Challenge.lean) and never imports Question. The [Comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`.

With Lean 4.35.0 and the committed Lake manifest, run

```sh
lake exe cache get
lake build Question Answer
lake env lean Answer.lean
```

## Sources and credit

- [Erdős problem 489](https://www.erdosproblems.com/489) and [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/489.lean). Statement material is adapted from The Formal Conjectures Authors under [Apache 2.0](LICENSE). We changed the module interfaces and restated the target for comparison.
- [Erdős 489, proof claim 36](https://www.erdosproblems.com/forum/thread/489/proof-claims#proof-claim-36) by Colin Snyder.
- [Related Lean development](https://github.com/plby/lean-proofs/tree/main/src/latest/ErdosProblems/Erdos489). Earlier formalization of the gap problem. This implementation uses its own packing, approximation and moving-window argument.

Xiru An directed the project. OpenAI Codex developed the rewritten Lean proofs, adapted the module interfaces and prepared the verification files. This repository contains a separate Lean implementation of a known mathematical argument. All claims about verification refer to the exact commit checked. See [formalization.yaml](formalization.yaml) for the provenance of the result.
