import Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Tauto

/-!
# Primes in a short interval

The only external input for the explicit estimate is the local bound `ThetaBound x`.
For x ≥ 4,000,000 this follows from Broadbent, Kadiri, Lumley, Ng and Wilk,
*Sharper bounds for the Chebyshev function θ(x)*, Corollary 11.2, case k = 2,
M₂ = 0.2 and X₀ = 3,594,641 (arXiv:2002.11068).
-/

namespace FactorialGaps

open Real

/-- A bound on the error of Chebyshev's theta function on the tail starting at x. -/
def ThetaBound (x : ℝ) : Prop :=
  ∀ t : ℝ, x ≤ t → |Chebyshev.theta t - t| ≤ t / (5 * (log t)^2)

theorem log_lower {x : ℝ} (hx : 4000000 ≤ x) : 15 < log x := by
  apply (lt_log_iff_exp_lt (by linarith : 0 < x)).2
  calc
    exp 15 = exp 1 ^ (15 : ℕ) := by rw [← exp_nat_mul]; norm_num
    _ ≤ (11 / 4 : ℝ)^15 := by
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_d9]) _
    _ < 4000000 := by norm_num
    _ ≤ x := hx

/-- The tenth term alone in the exponential series suffices to absorb
the additive cost of rounding both endpoints of the interval of values. -/
private lemma log_fourth {x : ℝ} (hx : 0 < x) (hl : 15 < log x) :
    2 * (log x)^4 < x := by
  have h₀ : 0 < log x := by linarith
  have h₆ : (15 : ℝ)^6 ≤ (log x)^6 :=
    pow_le_pow_left₀ (by norm_num) hl.le _
  have h₁ : 2 * (Nat.factorial 10 : ℝ) < (log x)^6 := by
    exact lt_of_lt_of_le (by norm_num [Nat.factorial]) h₆
  calc
    2 * (log x)^4 < (log x)^10 / (Nat.factorial 10 : ℝ) := by
      rw [lt_div_iff₀ (by positivity)]
      convert mul_lt_mul_of_pos_right h₁ (pow_pos h₀ 4) using 1 <;> ring
    _ ≤ exp (log x) := pow_div_factorial_le_exp (log x) h₀.le 10
    _ = x := exp_log hx

private lemma theta_window {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Chebyshev.theta y - Chebyshev.theta x = ∑ p ∈ window x y, log (p : ℝ) := by
  have hset : window x y = Nat.primesLE ⌊y⌋₊ \ Nat.primesLE ⌊x⌋₊ := by
    ext p
    simp only [mem_window, Finset.mem_sdiff, Nat.mem_primesLE, Nat.le_floor_iff hx,
      Nat.le_floor_iff (hx.trans hxy), ← not_le]
    tauto
  rw [hset, sub_eq_iff_eq_add]
  simp_rw [Chebyshev.theta_eq_sum_primesLE,
    Finset.sum_sdiff (Nat.primesLE_mono (Nat.floor_mono hxy))]

private lemma right_bounds {x : ℝ} (hx : 0 < x) (hl : 15 < log x) :
    x < right x ∧ right x < 2 * x := by
  have h₂ : 1 < (log x)^2 := by nlinarith
  have hd : 0 < (log x)^2 := by linarith
  have hu : x / (log x)^2 < x := (div_lt_iff₀ hd).2 (lt_mul_of_one_lt_right hx h₂)
  unfold right
  constructor
  · exact lt_add_of_pos_right x (div_pos hx hd)
  · linarith

/-- A lower estimate for the logarithmic weight of the window. -/
private lemma theta_gain {x : ℝ} (H : ThetaBound x) (hx : 0 < x)
    (hl : 15 < log x) :
    2 * x / (5 * (log x)^2) < Chebyshev.theta (right x) - Chebyshev.theta x := by
  obtain ⟨hxy, hy⟩ := right_bounds hx hl
  have h₀ : 0 < log x := by linarith
  have hlog : log x ≤ log (right x) := log_le_log hx hxy.le
  have e₁ := (abs_le.mp (H x le_rfl)).2
  have e₂ := (abs_le.mp (H (right x) hxy.le)).1
  have e₃ : right x / (5 * (log (right x))^2) ≤ right x / (5 * (log x)^2) := by
    have : 0 < right x := hx.trans hxy
    gcongr
  calc
    2 * x / (5 * (log x)^2) <
        right x - x - x / (5 * (log x)^2) - right x / (5 * (log x)^2) := by
      have hdiff : right x - x = x / (log x)^2 := by simp [right]
      rw [hdiff]
      field_simp
      linarith
    _ ≤ _ := by linarith

/-- Count primes by dividing the logarithmic weight by an upper bound
for the contribution from one prime. -/
private lemma window_count {x : ℝ} (H : ThetaBound x) (hx : 4000000 ≤ x) :
    x / (5 * (log x)^3) < ((window x (right x)).card : ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hl := log_lower hx
  have h₀ : 0 < log x := by linarith
  obtain ⟨hxy, hy⟩ := right_bounds hx₀ hl
  have hs : right x < x * x := hy.trans (by nlinarith)
  have hsum : ∑ p ∈ window x (right x), log (p : ℝ) ≤
      ((window x (right x)).card : ℝ) * (2 * log x) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp', -, hp₁⟩ := mem_window.mp hp
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast hp'.pos
    calc
      log (p : ℝ) ≤ log (x * x) := log_le_log hp₀ (hp₁.trans hs.le)
      _ = 2 * log x := by rw [log_mul hx₀.ne' hx₀.ne']; ring
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ 2 * log x)
  calc
    x / (5 * (log x)^3) * (2 * log x) = 2 * x / (5 * (log x)^2) := by field_simp
    _ < _ := theta_gain H hx₀ hl
    _ = _ := theta_window hx₀.le hxy.le
    _ ≤ _ := hsum

private lemma square_comparison {h x p : ℝ} (hx : 0 < x) (hh : 2 ≤ h)
    (hl : 15 < log x) (hhlog : 5 * (h + 1) < log x)
    (hp : x < p) (hp' : p ≤ right x) :
    (h - 1) * p^2 ≤ h * x^2 := by
  have h₀ : 0 < log x := by linarith
  have h₁ : 3 * (h - 1) ≤ (log x)^2 := by nlinarith
  have h₂ : p - x ≤ x / (log x)^2 := by unfold right at hp'; linarith
  have h₃ : p + x ≤ 3 * x := by linarith [(right_bounds hx hl).2]
  have h₄ : p^2 - x^2 ≤ x / (log x)^2 * (3 * x) := by
    rw [sq_sub_sq, mul_comm (p + x)]
    exact mul_le_mul h₂ h₃ (by linarith) (by positivity)
  have h₅ : (h - 1) * (p^2 - x^2) ≤ x^2 := by
    calc
      _ ≤ (h - 1) * (x / (log x)^2 * (3 * x)) :=
        mul_le_mul_of_nonneg_left h₄ (by linarith)
      _ = (3 * (h - 1) / (log x)^2) * x^2 := by ring
      _ ≤ 1 * x^2 := mul_le_mul_of_nonneg_right
        ((div_le_one (by positivity)).2 h₁) (sq_nonneg x)
      _ = _ := one_mul _
  linarith

private lemma deviation {h x p : ℝ} (hx : 0 < x) (hh : 0 ≤ h)
    (hl : 0 < log x) (hp : x < p) (hp' : p ≤ right x) :
    h * (p - x)^2 / p ≤ h * x / (log x)^4 := by
  have hdev : p - x ≤ x / (log x)^2 := by unfold right at hp'; linarith
  have hd : 0 ≤ p - x := sub_nonneg.mpr hp.le
  calc
    _ ≤ h * (x / (log x)^2)^2 / x := by gcongr
    _ = _ := by field_simp

private lemma many_values {h r x : ℝ} (hx : 0 < x) (hr : 0 ≤ r)
    (hl : 15 < log x) (hhlog : 5 * (h + 1) * r < log x) :
    r * (2 + h * x / (log x)^4) < x / (5 * (log x)^3) := by
  have h₀ : 0 < log x := by linarith
  have h₁ : 2 ≤ x / (log x)^4 :=
    (le_div_iff₀ (by positivity)).2 (log_fourth hx hl).le
  calc
    _ ≤ r * (x / (log x)^4 + h * x / (log x)^4) := by gcongr
    _ = (5 * (h + 1) * r) * (x / (5 * (log x)^4)) := by ring
    _ < log x * (x / (5 * (log x)^4)) :=
      mul_lt_mul_of_pos_right hhlog (by positivity)
    _ = _ := by field_simp

/-- Uniform short-interval estimates for the case h = 2, r = 1 and
for arbitrary fixed h and r once the logarithmic threshold is passed. -/
theorem estimates {x : ℝ} (H : ThetaBound x) {h r : ℕ}
    (hx : 4000000 ≤ x) (hh : 2 ≤ h) (hr : 1 ≤ r)
    (hL : 5 * ((h:ℝ) + 1) * r < log x) :
    (h:ℝ) ≤ x ∧
    (∀ p ∈ window x (right x),
      ((h:ℝ) - 1) * (p:ℝ)^2 ≤ (h:ℝ) * x^2 ∧
      (h:ℝ) * ((p:ℝ) - x)^2 / p ≤ (h:ℝ) * x / (log x)^4) ∧
    (r:ℝ) * (2 + (h:ℝ) * x / (log x)^4) < ((window x (right x)).card : ℝ) := by
  have hx₀ : 0 < x := by linarith
  have hl := log_lower hx
  have hh' : 2 ≤ (h:ℝ) := by exact_mod_cast hh
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have h₁ : 5 * ((h:ℝ) + 1) < log x :=
    lt_of_le_of_lt (le_mul_of_one_le_right (by positivity) hr') hL
  refine ⟨?_, ?_, (many_values hx₀ (by positivity) hl hL).trans (window_count H hx)⟩
  · linarith [log_le_sub_one_of_pos hx₀]
  · intro p hp
    obtain ⟨-, hp₁, hp₂⟩ := mem_window.mp hp
    exact ⟨square_comparison hx₀ hh' hl h₁ hp₁ hp₂,
      deviation hx₀ (by positivity) (by linarith) hp₁ hp₂⟩

end FactorialGaps
