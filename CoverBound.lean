/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FiniteCover
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# A uniform estimate for the finite covering construction
-/

@[expose] public section

open scoped Pointwise

namespace AbsQuant

/-- Rounding a base up by one costs at most a factor of two when the base is
at least twice the exponent. This is Bernoulli's inequality applied backwards. -/
private theorem succ_pow_le_twice (q e : ℕ) (he : 2 * e ≤ q) :
    (q + 1) ^ e ≤ 2 * q ^ e := by
  have hd : (0 : ℝ) < q + 1 := by positivity
  have he' : (2 : ℝ) * e ≤ q := by exact_mod_cast he
  have hratio : (0 : ℝ) ≤ q / (q + 1) := by positivity
  have hber := one_add_mul_sub_le_pow (show (-1 : ℝ) ≤ q / (q + 1) by linarith) e
  have hhalf : (1 : ℝ) / 2 ≤ 1 + e * ((q : ℝ) / (q + 1) - 1) := by
    calc
      (1 : ℝ) / 2 ≤ (q + 1 - (e : ℝ)) / (q + 1) := (le_div_iff₀ hd).2 (by linarith)
      _ = 1 + e * ((q : ℝ) / (q + 1) - 1) := by field_simp; ring
  have h := hhalf.trans hber
  rw [div_pow, le_div_iff₀ (pow_pos hd e)] at h
  have h' : ((q : ℝ) + 1) ^ e ≤ 2 * (q : ℝ) ^ e := by linarith
  exact_mod_cast h'

/-- Choosing a base near the $(2k-1)$-st root of $n$ gives a covering
basis of size at most $10\sqrt n/k$ once $n \ge (k^4)^{2k-1}$. -/
theorem cover_bound (n k : ℕ) (hk : 2 ≤ k) (hn : (k ^ 4) ^ (2 * k - 1) ≤ n)
    (A : Finset ℕ) (hAsub : A ⊆ Finset.Icc 1 n) (hA : (A.card : ℝ) ≤ Real.sqrt n) :
    ∃ B : Finset ℤ, A.map Nat.castEmbedding ⊆ B + B ∧
      (B.card : ℝ) ≤ 10 * Real.sqrt n / k := by
  let e := 2 * k - 1
  let q := Erdos806.rootFloor e n
  let p := q ^ (k - 1)
  have hkpos : 0 < k := by omega
  have hepos : 0 < e := by dsimp [e]; omega
  have hk4 : 0 < k ^ 4 := pow_pos hkpos _
  have hnpos : 0 < n := (pow_pos hk4 _).trans_le hn
  have hq4 : k ^ 4 ≤ q := Erdos806.le_rootFloor e n (k ^ 4) hepos hk4 hn
  have hksq : k ≤ k ^ 2 := by nlinarith
  have hqbig : 2 * e ≤ q := by
    have h2 : 4 * k ≤ k ^ 4 := by
      nlinarith only [Nat.mul_le_mul_left k (Nat.pow_le_pow_left hk 3)]
    dsimp [e]
    omega
  have hq : 1 < q := by omega
  have hp : 1 ≤ p := Nat.succ_le_of_lt (pow_pos (by omega : 0 < q) _)
  -- The ceiling error in the root is uniform in the varying exponent.
  have hround : n ≤ 2 * q ^ e :=
    (Erdos806.lt_succ_rootFloor_pow e n hepos).le.trans (succ_pow_le_twice q e hqbig)
  have hexp : q ^ e = p * q ^ k := by
    dsimp [p, e]
    rw [← pow_add]
    congr 1
    omega
  have hquot : n / q ^ k ≤ 2 * p := by
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (pow_pos (by omega : 0 < q) _)]
    rw [hexp] at hround
    nlinarith [pow_pos (by omega : 0 < q) k]
  -- The lower root bound absorbs the universal-set and quotient terms.
  have hsqrt : (k ^ 2 : ℕ) * (p : ℝ) ≤ Real.sqrt n := by
    have h := Erdos806.rootFloor_sqrt_lower n q k (k ^ 2) hkpos
      (Erdos806.rootFloor_pow_le e n hnpos) (by simpa [← pow_mul] using hq4)
    simpa [p] using h
  obtain ⟨B, hcover, hcard⟩ := Erdos806.finite_cover n q k hq hkpos A hAsub
  refine ⟨B, hcover, ?_⟩
  have hmul : B.card * k ≤ (k * p + 2 * (A.card / k + (2 * p + 1))) * k := by
    apply Nat.mul_le_mul_right
    exact hcard.trans (by dsimp [p]; gcongr)
  have hpk : p * k ≤ k ^ 2 * p := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right p hksq
  have hkp : k ≤ k ^ 2 * p := hksq.trans (by simpa using Nat.mul_le_mul_left (k ^ 2) hp)
  have hb : B.card * k ≤ 7 * (k ^ 2 * p) + 2 * A.card := by
    nlinarith [Nat.div_mul_le_self A.card k]
  have hb' : (B.card : ℝ) * k ≤ 7 * ((k ^ 2 : ℕ) * (p : ℝ)) + 2 * A.card := by
    exact_mod_cast hb
  apply (le_div_iff₀ (by exact_mod_cast hkpos : (0 : ℝ) < k)).2
  linarith [Real.sqrt_nonneg (n : ℝ)]

end AbsQuant
