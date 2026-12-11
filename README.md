# Quantitative additive bases for Erdős problem 806

For every integer $n\ge 65\,536$ and every $A\subseteq\{1,\ldots,n\}$ with
$|A|\le\sqrt n$, there is a finite set $B\subseteq\mathbb Z$ such that
$A\subseteq B+B$ and

$$
|B|\le 320\,\frac{\log\log n}{\log n}\sqrt n.
$$

The Lean theorem in [Solution.lean](Solution.lean) has the same eventual formulation as
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/334af2a7f610b06810bb41a31f7c2996906a7401/FormalConjectures/ErdosProblems/806.lean#L66).

## Proof

Choose the largest integer $k\le n$ with $k^{8k}\le n$.
For $n\ge 2^{16}$ we have $k\ge 2$.
The inequalities for $k$ and $k+1$ give
$\log n\le 32k\log\log n$. [Parameters.lean](Parameters.lean)

Put $e=2k-1$ and let $q$ be the largest integer whose $e$-th power is at most $n$.
Then $q\ge k^4$. Bernoulli's inequality bounds the rounding loss:
$(q+1)^e\le 2q^e$. Substituting these parameters into the finite covering
construction gives $|B|\le 10\sqrt n/k$. [CoverBound.lean](CoverBound.lean)

The base-digit construction and integer-root lemmas in [FiniteCover.lean](FiniteCover.lean)
are adapted under Apache 2.0 from the earlier
[formalization of the qualitative bound](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos806.lean).
The mathematical source is Alon, Bukh and Sudakov,
[Discrete Kakeya-type problems and small bases](https://doi.org/10.1007/s11856-009-0115-9)
(Israel Journal of Mathematics, 2009).

## Verification

The project pins Lean 4.35.0 and Mathlib in the Lake manifest. Run:

```sh
lake exe cache get
lake --wfail build Solution
lake build Challenge
lake comparator --config comparator.json
```

The solution and its dependencies contain no proof placeholders.
As required by the Palomar template, [Challenge.lean](Challenge.lean) repeats the
statement with a specification-only placeholder. The solution does not import it.
The target depends only on `propext`, `Classical.choice` and `Quot.sound`.
