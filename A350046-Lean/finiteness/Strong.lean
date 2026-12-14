import Estimates
import PrimeNumberTheoremAnd.StrongPNT

/-!
# An unconditional bound for all sufficiently large starting points

This file uses the formalized strong prime number theorem. No explicit
numerical bound on the error term for Chebyshev's theta function is assumed.
-/

namespace FactorialGaps

open Filter Real

/-- Bound the strong prime number theorem's error by x / (10 log² x).
The sixth term of exp(c √L) suffices, with L = log x. -/
private lemma pnt_remainder {x c K : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hl : 0 < log x) (hK : 7200 * K / c^6 ≤ log x) :
    K * (x * exp (-c * (log x)^((1:ℝ)/2))) ≤ x / (10 * (log x)^2) := by
  have hlower : 10 * K * (log x)^2 ≤ exp (c * √(log x)) := by
    have hlc : 7200 * K ≤ log x * c^6 := (div_le_iff₀ (by positivity)).mp hK
    calc
      _ ≤ c^6 * (log x)^3 / 720 := by
        linarith only [mul_le_mul_of_nonneg_right hlc (sq_nonneg (log x))]
      _ = (c * √(log x))^6 / (Nat.factorial 6 : ℝ) := by
        rw [mul_pow, show (√(log x))^6 = (log x)^3 from by
          rw [show (6:ℕ) = 2*3 by decide, pow_mul, sq_sqrt hl.le]]
        norm_num [Nat.factorial]
      _ ≤ _ := pow_div_factorial_le_exp _ (by positivity) _
  rw [← sqrt_eq_rpow, neg_mul, exp_neg]
  field_simp
  linarith

/-- Bound the contribution from proper prime powers.
For log x ≥ 400 · 7! we have (20 log³ x)² ≤ x. -/
private lemma powers_remainder {x : ℝ} (hx : 1 ≤ x) (hl : 2016000 ≤ log x) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ x / (10 * (log x)^2) := by
  have hx₀ : 0 < x := by linarith
  have hl₀ : 0 < log x := by linarith
  have hs : 20 * (log x)^3 ≤ √x := by
    apply le_sqrt_of_sq_le
    calc
      _ ≤ (log x)^7 / (Nat.factorial 7 : ℝ) := by
        norm_num [Nat.factorial]
        linarith only [mul_le_mul_of_nonneg_right hl (pow_pos hl₀ 6).le]
      _ ≤ exp (log x) := pow_div_factorial_le_exp _ hl₀.le _
      _ = x := exp_log hx₀
  refine (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (20 * (log x)^3) * √x := by ring
    _ ≤ √x * √x := mul_le_mul_of_nonneg_right hs (sqrt_nonneg _)
    _ = x := mul_self_sqrt hx₀.le

/-- For all sufficiently large x, the theta estimate holds for every t ≥ x.
This theorem leaves the lower endpoint unspecified. -/
theorem theta_eventually : ∀ᶠ x in atTop, ThetaBound x := by
  obtain ⟨c, hc, h⟩ := StrongPNT
  obtain ⟨K, hK⟩ := h.bound
  have he : ∀ᶠ t : ℝ in atTop,
      |Chebyshev.theta t - t| ≤ t / (5 * (log t)^2) := by
    filter_upwards [hK, eventually_ge_atTop (1 : ℝ),
      tendsto_log_atTop.eventually (eventually_ge_atTop 2016000),
      tendsto_log_atTop.eventually (eventually_ge_atTop (7200 * K / c^6))]
      with t hψ ht hl hLc
    have ht₀ : 0 < t := by linarith
    have hl₀ : 0 < log t := by linarith
    have hψ' : |Chebyshev.psi t - t| ≤ t / (10 * (log t)^2) := by
      simp only [Pi.sub_apply, ChebyshevPsi, id_eq, norm_eq_abs,
        abs_of_pos (mul_pos ht₀ (exp_pos _))] at hψ
      exact hψ.trans (pnt_remainder hc ht₀ hl₀ hLc)
    have hθ := powers_remainder ht hl
    rw [abs_sub_comm] at hθ
    calc
      _ ≤ _ := abs_sub_le (Chebyshev.theta t) (Chebyshev.psi t) t
      _ ≤ t / (10 * (log t)^2) + t / (10 * (log t)^2) := add_le_add hθ hψ'
      _ = _ := by ring
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp he
  exact eventually_atTop.mpr ⟨x₀, fun _ hx t ht => hx₀ t (hx.trans ht)⟩

end FactorialGaps
