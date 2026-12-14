import Wording
import Large
import Four
import Upper

namespace FactorialGaps
open Real

theorem exact_below_billion_squared (m : ℕ) (hm : m < 2 * 1000000000^2) :
    (Original m ↔ m ∈ terms) ∧ (1799 ≤ m → HasGap m 2) ∧ (m = 1798 → ¬ HasGap m 2) := by
  rw [original_iff]
  exact finite_billion fourPrimes m hm

theorem exact_of_schoenfeld
    (H : ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < √x * log x ^ 2 / (8 * π))
    (m : ℕ) :
    (Original m ↔ m ∈ terms) ∧ (1799 ≤ m → HasGap m 2) ∧ (m = 1798 → ¬ HasGap m 2) := by
  by_cases h : m < 2 * 1000000000^2
  · exact exact_below_billion_squared m h
  have hd := large_of_schoenfeld H m (by omega)
  have ht : ∀ n ∈ terms, n < 1799 := by decide
  have hmem : m ∉ terms := by
    intro hin
    have := ht m hin
    omega
  rw [original_iff]
  exact ⟨iff_of_false (gap_bad hd) hmem, fun _ => hd, by intro hh; omega⟩

end FactorialGaps
