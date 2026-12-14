import Schoenfeld
import Pigeon

namespace FactorialGaps
open Real

/-- Above the last finite interval we can force a collision by counting primes. -/
theorem large_of_schoenfeld
    (H : ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < √x * log x ^ 2 / (8 * π))
    (m : ℕ) (hm : 2 * 1000000000^2 ≤ m) : HasGap m 2 := by
  let x := √((m:ℝ)/2)
  have hx : 1000000000 ≤ x := by
    have h : 2 * (1000000000:ℝ)^2 ≤ (m:ℝ) := by exact_mod_cast hm
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have he : (m:ℝ) = (↑(2 : ℕ) : ℝ)*x^2 := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    norm_num; ring
  obtain ⟨y,B,hb,hw,hc⟩ := from_schoenfeld H hx
  have hr : HasRun m 2 1 := by
    apply run_of_count (x := x) (y := y) (B := B) (by norm_num; linarith) le_rfl le_rfl he hb
    · simp only [Nat.cast_ofNat]
      exact hw
    · simpa only [Nat.cast_one, one_mul] using hc
  exact hr.gap le_rfl

end FactorialGaps
