module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Scalar inequalities behind the small perturbation. -/

@[expose] public section
noncomputable section

namespace CliqueCounterexample

def eps : ℝ := (1 / 2) ^ (24 : ℕ)

theorem eps_pos : 0 < eps := by unfold eps; positivity
theorem eps_le_one : eps ≤ 1 := by unfold eps; norm_num

/-- A finite binomial estimate, avoiding any use of a real exponent. -/
theorem small_power (y : ℝ) (hy : 0 ≤ y) (j : ℕ)
    (hj : 2 * (j : ℝ) * y ≤ 1) : (1+y)^j ≤ 1+2*(j : ℝ)*y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ] at hj ⊢
    have hj' : 2 * (j : ℝ) * y ≤ 1 := by nlinarith only [hj, hy]
    rw [pow_succ]
    calc
      _ ≤ (1+2*(j : ℝ)*y) * (1+y) :=
        mul_le_mul_of_nonneg_right (ih hj') (by positivity)
      _ ≤ 1+2*((j : ℝ)+1)*y := by
        nlinarith only [mul_le_mul_of_nonneg_right hj' hy]

theorem scale_gap (n k m e : ℕ) (hk : k ≤ n) (hk0 : 0 < k) (hb : 3 * n + 1 + 24 * e ≤ 24 * m) :
    (4 : ℝ)^n * eps^m ≤ eps^e / (2 * k) := by
  have hK : (2 : ℝ) * k ≤ (2 : ℝ)^(n+1) := by
    rw [pow_succ, mul_comm]
    gcongr
    exact_mod_cast (hk.trans (n.lt_two_pow_self).le)
  have hp : 0 < (2 : ℝ) * k := by positivity
  apply (le_div_iff₀ hp).2
  calc
    _ ≤ ((4 : ℝ)^n * eps^m) * (2 : ℝ)^(n+1) :=
      mul_le_mul_of_nonneg_left hK (by positivity [eps_pos])
    _ = (2 : ℝ)^(3*n+1) * (1/2 : ℝ)^(24*m) := by
      have h4 : (4 : ℝ)^n = (2 : ℝ)^(2*n) := by rw [pow_mul]; norm_num
      have hm : eps^m = (1/2 : ℝ)^(24*m) := by rw [eps, pow_mul]
      rw [h4, hm, mul_right_comm, ← pow_add, show 2*n+(n+1)=3*n+1 by omega]
    _ ≤ (2 : ℝ)^(3*n+1) * (1/2 : ℝ)^(3*n+1+24*e) := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb) (by positivity)
    _ = eps^e := by
      have hm : eps^e = (1/2 : ℝ)^(24*e) := by rw [eps, pow_mul]
      rw [hm, pow_add (1/2 : ℝ), ← mul_assoc, ← mul_pow]
      norm_num

theorem gap_ineq (n d m : ℕ) (hd : 0 < d) (hn : d + 2 ≤ n)
    (hsum : n * d ≤ 2 * m) : 3 * n + 1 + 24 * ((d+1).choose 2) ≤ 24 * m := by
  have hchoose : (((d+1).choose 2 : ℕ) : ℝ) = (d : ℝ) * (d + 1) / 2 := by
    rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one]
    ring
  have hn3 : 3 ≤ n := by omega
  have hs : (n : ℝ) * d ≤ 2 * m := by exact_mod_cast hsum
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hnR : (d : ℝ) + 2 ≤ n := by exact_mod_cast hn
  have h3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  have h : (3 : ℝ) * n + 1 + 24 * ((d+1).choose 2 : ℕ) ≤ 24 * m := by
    nlinarith only [hs, hdR, hnR, h3R, hchoose,
      mul_nonneg (sub_nonneg.mpr hdR) (sub_nonneg.mpr hnR)]
  exact_mod_cast h

end CliqueCounterexample
