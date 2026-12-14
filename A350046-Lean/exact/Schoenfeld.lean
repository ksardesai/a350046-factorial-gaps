import Estimates
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# An explicit alternative using Schoenfeld's estimate for ψ

The interval here has width x / (4 log x). Its larger width allows us to
treat ψ − θ using Mathlib's general bound for higher prime powers.
-/

namespace FactorialGaps

open Real

private lemma log_twenty {x : ℝ} (hx : 1000000000 ≤ x) : 20 < log x := by
  apply (lt_log_iff_exp_lt (by linarith : 0 < x)).2
  calc
    exp 20 = exp 1 ^ (20 : ℕ) := by rw [← exp_nat_mul]; norm_num
    _ ≤ (11 / 4 : ℝ)^20 :=
      pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ < 1000000000 := by norm_num
    _ ≤ x := hx

/-- For L ≥ 20 the tangent at 3 proves exp(L/6) ≥ 4L/3. -/
private lemma sqrt_log_cube {x : ℝ} (hx : 0 < x) (hl : 20 < log x) :
    2 * (log x)^3 ≤ √x := by
  have hl₀ : 0 < log x := by linarith
  have h₃ : 20 ≤ exp 3 := by
    calc
      (20:ℝ) ≤ (2.718:ℝ)^3 := by norm_num
      _ ≤ exp 1 ^ 3 :=
        pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _
      _ = exp 3 := by rw [← exp_nat_mul]; norm_num
  have ht : 4 * log x / 3 ≤ exp (log x / 6) := by
    calc
      4 * log x / 3 ≤ 20 * (log x / 6 - 3 + 1) := by linarith
      _ ≤ exp 3 * exp (log x / 6 - 3) :=
        mul_le_mul h₃ (add_one_le_exp _) (by linarith) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  apply le_sqrt_of_sq_le
  calc
    (2 * (log x)^3)^2 ≤ (4 * log x / 3)^6 := by linarith [pow_pos hl₀ 6]
    _ ≤ exp (log x / 6)^6 := pow_le_pow_left₀ (by positivity) ht _
    _ = exp (log x) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    _ = x := exp_log hx

/-- The upper and lower error bounds are asymmetric because θ ≤ ψ. -/
private lemma theta_from_psi {x : ℝ} (hx : 1000000000 ≤ x)
    (hψ : |Chebyshev.psi x - x| < √x * log x ^ 2 / (8 * π)) :
    Chebyshev.theta x - x ≤ x / (48 * log x) ∧
    x - Chebyshev.theta x ≤ 17 * x / (240 * log x) := by
  have hx₀ : 0 < x := by linarith
  have hl := log_twenty hx
  have hl₀ : 0 < log x := by linarith
  have hs := sqrt_log_cube hx₀ hl
  have hsx := mul_self_sqrt hx₀.le
  have ha : |Chebyshev.psi x - x| ≤ x / (48 * log x) := by
    calc
      _ ≤ √x * log x ^ 2 / 24 := hψ.le.trans
        (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith [pi_gt_three]))
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith only [mul_le_mul_of_nonneg_left hs (sqrt_nonneg x), hsx]
  have hb : Chebyshev.psi x - Chebyshev.theta x ≤ x / (20 * log x) := by
    have hb' : 40 * (log x)^2 ≤ √x := by
      linarith only [hs, mul_le_mul_of_nonneg_right hl.le (sq_nonneg (log x))]
    refine (Chebyshev.psi_sub_theta_le (by linarith : 1 ≤ x)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hb' (sqrt_nonneg x), hsx]
  obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
  refine ⟨by linarith [Chebyshev.theta_le_psi x], ?_⟩
  calc
    x - Chebyshev.theta x ≤ x / (48 * log x) + x / (20 * log x) := by linarith
    _ = 17 * x / (240 * log x) := by ring

private lemma theta_on_window {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Chebyshev.theta y - Chebyshev.theta x = ∑ p ∈ window x y, log (p : ℝ) := by
  have hset : window x y = Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [mem_window, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hx,
      Nat.le_floor_iff (hx.trans hxy), ← not_le]
    tauto
  rw [hset, sub_eq_iff_eq_add]
  simp_rw [Chebyshev.theta_eq_sum_primesLE,
    Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hxy))]

private lemma logarithmic_gain {x y : ℝ}
    (H : ∀ t : ℝ, 73.2 ≤ t → |Chebyshev.psi t - t| < √t * log t ^ 2 / (8 * π))
    (hx : 1000000000 ≤ x) (hxy : x < y) (hy : y ≤ 21 * x / 20)
    (he : y - x = x / (4 * log x)) :
    3 * x / (20 * log x) ≤ Chebyshev.theta y - Chebyshev.theta x := by
  have hx₀ : 0 < x := by linarith
  have hy₀ := hx₀.trans hxy
  have hl : 0 < log x := by linarith [log_twenty hx]
  have hlog := log_le_log hx₀ hxy.le
  have ha := (theta_from_psi hx (H x (by linarith))).1
  have hb := (theta_from_psi (hx.trans hxy.le) (H y (by linarith))).2
  have hc : 17 * y / (240 * log y) ≤ 17 * (21 * x / 20) / (240 * log x) := by
    gcongr
  calc
    3 * x / (20 * log x) ≤
      y - x - x / (48 * log x) - 17 * (21 * x / 20) / (240 * log x) := by
        rw [he]
        field_simp
        linarith
    _ ≤ _ := by linarith

/-- Schoenfeld's estimate supplies enough primes for a repeated score. -/
theorem from_schoenfeld
    (H : ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < √x * log x ^ 2 / (8 * π))
    {x : ℝ} (hx : 1000000000 ≤ x) :
    ∃ y B : ℝ, 0 ≤ B ∧
      (∀ p ∈ window x y, ((2:ℝ)-1)*(p:ℝ)^2 ≤ (2:ℝ)*x^2 ∧
        2*((p:ℝ)-x)^2 / p ≤ B) ∧
      2+B ≤ ((window x y).card:ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hl := log_twenty hx
  have hl₀ : 0 < log x := by linarith
  let y := x + x / (4 * log x)
  have he : y - x = x / (4 * log x) := by simp [y]
  have hxy : x < y := lt_add_of_pos_right _ (by positivity)
  have hy : y ≤ 21 * x / 20 := by
    have : x / (4 * log x) ≤ x / 20 :=
      div_le_div_of_nonneg_left hx₀.le (by norm_num) (by linarith)
    linarith
  have hl' : log y ≤ 21 * log x / 20 := by
    calc
      log y ≤ log (exp 1 * x) :=
        log_le_log (hx₀.trans hxy) (by nlinarith [exp_one_gt_two])
      _ = 1 + log x := by rw [log_mul (exp_pos _).ne' hx₀.ne', log_exp]
      _ ≤ _ := by linarith
  refine ⟨y, x / (8 * log x ^ 2), by positivity, ?_, ?_⟩
  · intro p hp
    obtain ⟨-, hxp, hpy⟩ := mem_window.mp hp
    constructor
    · have hs := pow_le_pow_left₀ (Nat.cast_nonneg p) (hpy.trans hy) 2
      linarith [sq_nonneg x]
    · have hd : 0 ≤ (p:ℝ) - x := by linarith
      have hd' : (p:ℝ) - x ≤ x / (4 * log x) := by linarith
      calc
        _ ≤ 2 * (x / (4 * log x)) ^ 2 / x := by gcongr
        _ = _ := by field_simp; norm_num
  · have hs : 112 * log x ^ 2 ≤ x := by
      have hs₁ : 12 * log x ≤ √x := by
        have h₂ : 6 ≤ (log x)^2 := by nlinarith
        linarith only [sqrt_log_cube hx₀ hl, mul_le_mul_of_nonneg_right h₂ hl₀.le]
      have hs₂ := pow_le_pow_left₀ (by positivity) hs₁ 2
      rw [sq_sqrt hx₀.le] at hs₂
      linarith [sq_nonneg (log x)]
    have hg := logarithmic_gain H hx hxy hy he
    have hsum : ∑ p ∈ window x y, log (p : ℝ) ≤
        ((window x y).card : ℝ) * (21 * log x / 20) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp', -, hp₁⟩ := mem_window.mp hp
      exact (log_le_log (by exact_mod_cast hp'.pos) hp₁).trans hl'
    calc
      2 + x / (8 * log x ^ 2) ≤ x / (7 * log x ^ 2) := by field_simp; linarith
      _ ≤ _ := by
        apply le_of_mul_le_mul_right _ (by positivity : 0 < 21 * log x / 20)
        calc
          _ = 3 * x / (20 * log x) := by field_simp; norm_num
          _ ≤ _ := hg
          _ = _ := theta_on_window hx₀.le hxy.le
          _ ≤ _ := hsum

end FactorialGaps
