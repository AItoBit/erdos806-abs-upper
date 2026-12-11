module

public import CoverBound
public import Parameters

/-!
# The quantitative Alon–Bukh–Sudakov bound

Combine the finite covering estimate with the maximal admissible integer parameter.
The proof gives the absolute constant $320$.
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
  refine ⟨320, ?_⟩
  filter_upwards [AbsQuant.eventually_parameters, eventually_ge_atTop (2 : ℕ)] with n hp hn
  obtain ⟨k, hk, hpow, hlog⟩ := hp
  intro A hAsub hA
  obtain ⟨B, hcover, hB⟩ := AbsQuant.cover_bound n k hk hpow A hAsub hA
  refine ⟨B, hcover, hB.trans ?_⟩
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hnR : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hcoef : (10 : ℝ) / k ≤ 320 * Real.log (Real.log n) / Real.log n := by
    apply (div_le_div_iff₀ hkR (Real.log_pos hnR)).2
    nlinarith only [hlog]
  calc
    10 * √(n : ℝ) / k = (10 / (k : ℝ)) * √(n : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
