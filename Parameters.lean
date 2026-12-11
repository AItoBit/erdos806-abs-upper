module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace AbsQuant

/-- A largest integer below the threshold $k^{8k} \le n$ gives both the
power bound for the finite construction and the required logarithmic scale. -/
theorem eventually_parameters :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ k : ℕ, 2 ≤ k ∧ (k ^ 4) ^ (2 * k - 1) ≤ n ∧
      Real.log (n : ℝ) ≤ 32 * (k : ℝ) * Real.log (Real.log (n : ℝ)) := by
  filter_upwards [Filter.eventually_ge_atTop (2 ^ (8 * 2) : ℕ)] with n hn
  let k := Nat.findGreatest (fun j => j ^ (8 * j) ≤ n) n
  have hn₂ : 2 ≤ n := le_trans (by decide : 2 ≤ 2 ^ (8 * 2)) hn
  have hk : 2 ≤ k := Nat.le_findGreatest (P := fun j => j ^ (8 * j) ≤ n) hn₂ hn
  have hpow : k ^ (8 * k) ≤ n :=
    Nat.findGreatest_spec (P := fun j => j ^ (8 * j) ≤ n) hn₂ hn
  have hnext : n < (k + 1) ^ (8 * (k + 1)) := by
    by_cases hkn : k + 1 ≤ n
    · exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => j ^ (8 * j) ≤ n)
        (show k < k + 1 by omega) hkn)
    · have hbase : k + 1 ≤ (k + 1) ^ (8 * (k + 1)) := by
        simpa using Nat.pow_le_pow_right (by omega : 0 < k + 1)
          (by omega : 1 ≤ 8 * (k + 1))
      exact (lt_of_not_ge hkn).trans_le hbase
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by omega : 0 < k) (by omega)).trans hpow
  · have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hlogk : (1 / 2 : ℝ) ≤ Real.log k :=
      hlog₂.trans (Real.log_le_log (by norm_num) hkR)
    have hlo : (8 * (k : ℝ)) * Real.log k ≤ Real.log n := by
      have h := Real.log_le_log (by positivity : 0 < (k : ℝ) ^ (8 * k))
        (show (k : ℝ) ^ (8 * k) ≤ n by exact_mod_cast hpow)
      simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] using h
    have hhi : Real.log n ≤ (8 * ((k : ℝ) + 1)) * Real.log ((k : ℝ) + 1) := by
      have h := Real.log_le_log (by positivity : 0 < (n : ℝ))
        (show (n : ℝ) ≤ ((k : ℝ) + 1) ^ (8 * (k + 1)) by exact_mod_cast hnext.le)
      simpa only [Real.log_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using h
    have hkle : (k : ℝ) + 1 ≤ Real.log n := by
      nlinarith [mul_le_mul_of_nonneg_left hlogk (show (0 : ℝ) ≤ k by positivity)]
    have hlogle := Real.log_le_log (by positivity : 0 < (k : ℝ) + 1) hkle
    have hnonneg : 0 ≤ Real.log (Real.log n) :=
      Real.log_nonneg (by linarith)
    calc
      Real.log n ≤ _ := hhi
      _ ≤ 8 * ((k : ℝ) + 1) * Real.log (Real.log n) :=
        mul_le_mul_of_nonneg_left hlogle (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hnonneg

end AbsQuant
