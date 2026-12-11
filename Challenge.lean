module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Ring.CharZero
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Small additive bases for sets of size at most the square root of the interval length

The statement is the integer-interval upper bound described in the introduction of
Alon, Bukh and Sudakov, *Discrete Kakeya-type problems and small bases* (2009).
-/

@[expose] public section

open Filter
open scoped Pointwise Real

/-- The quantitative additive basis bound of Alon, Bukh and Sudakov
for subsets of the first $n$ positive integers of size at most $\sqrt n$. -/
theorem Erdos806.erdos_806.variants.alon_bukh_sudakov : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → (A.card : ℝ) ≤ √n →
      ∃ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B ∧
        (B.card : ℝ) ≤ C * Real.log (Real.log n) / Real.log n * √n := by
  sorry
