import Pigeon
import Strong

/-!
# Unconditional results for OEIS A350046

This module depends on the proved strong prime number theorem. It neither
uses an explicit numerical prime estimate nor imports the finite computations.
-/
namespace FactorialGaps
open Filter Real

private theorem run_from_bound {m h r : ℕ} {x : ℝ}
    (hh : 2 ≤ h) (hr : 1 ≤ r) (hm : (m:ℝ) = h*x^2)
    (hx : 4000000 ≤ x) (hL : 5 * ((h:ℝ)+1) * r < log x) (H : ThetaBound x) :
    HasRun m h r := by
  obtain ⟨hle, hw, hc⟩ := estimates H hx hh hr hL
  have hx0 : 0 < x := by linarith
  exact run_of_count hle hh hr hm (by positivity) hw hc.le

/-- Arbitrarily long consecutive runs of positive differences divisible by 2h
exist in every sufficiently large factorial, for each fixed h ≥ 2. -/
theorem long_runs (h r : ℕ) (hh : 2 ≤ h) (hr : 1 ≤ r) :
    ∀ᶠ m : ℕ in atTop, HasRun m h r := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  let x := fun m : ℕ => √((m:ℝ)/h)
  have hx : Tendsto x atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const hp)
  filter_upwards [hx.eventually theta_eventually, hx.eventually (eventually_ge_atTop 4000000),
    (tendsto_log_atTop.comp hx).eventually (eventually_gt_atTop (5 * ((h:ℝ)+1) * r))]
    with m hθ hm hlog
  apply run_from_bound hh hr _ hm hlog hθ
  unfold x
  rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hp.ne']

/-- A positive multiple of four eventually occurs, with no assumed estimate. -/
theorem eventually_four : ∀ᶠ m : ℕ in atTop, HasGap m 2 := by
  filter_upwards [long_runs 2 1 le_rfl le_rfl] with m hr
  exact hr.gap le_rfl

/-- The question as posed by Devansh Singh in A350046. -/
theorem a350046_finite : {m : ℕ | Good m}.Finite := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_four
  apply (Set.finite_Iio N).subset
  exact fun m hm => show m < N from lt_of_not_ge fun h => gap_bad (hN m h) hm

/-- The numerical version isolates exactly where an explicit external
estimate would be needed. The asymptotic results above do not use it. -/
theorem explicit_large (H : ThetaBound 4000000) (m : ℕ) (hm : 2 * 4000000^2 ≤ m) :
    HasGap m 2 := by
  let x := √((m:ℝ)/2)
  have hx : 4000000 ≤ x := by
    have h : 2 * (4000000:ℝ)^2 ≤ (m:ℝ) := by exact_mod_cast hm
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : (m:ℝ) = (↑(2 : ℕ) : ℝ)*x^2 := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    norm_num; ring
  have hl : 5 * ((↑(2 : ℕ) : ℝ) + 1) * (↑(1 : ℕ) : ℝ) < log x := by
    norm_num
    linarith [log_lower hx]
  exact (run_from_bound (h := 2) (r := 1) le_rfl le_rfl he hx hl
    (fun t ht => H t (hx.trans ht))).gap le_rfl

end FactorialGaps
