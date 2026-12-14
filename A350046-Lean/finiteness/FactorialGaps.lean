import Statement
import Four
import FiniteK

/-!
The finite calculation uses kernel reduction. The explicit analytic estimate
in the paper is an argument of exact_of_theta. No estimate is assumed in
original_finite or in the separate proof of the finite range below.
-/
namespace FactorialGaps

theorem exact_below (m : ℕ) (hm : m < 2 * 4000000^2) :
    (Original m ↔ m ∈ terms) ∧ (1799 ≤ m → HasGap m 2) ∧ (m = 1798 → ¬ HasGap m 2) := by
  rw [original_iff]
  exact finite_result fourPrimes m hm

theorem cutoff_witness : ¬ HasGap 1798 2 :=
  (exact_below 1798 (by decide)).2.2 rfl

theorem exact_of_theta (H : ThetaBound 4000000) (m : ℕ) :
    (Original m ↔ m ∈ terms) ∧ (1799 ≤ m → HasGap m 2) ∧ (m = 1798 → ¬ HasGap m 2) := by
  by_cases h : m < 2 * 4000000^2
  · exact exact_below m h
  have hd := explicit_large H m (by omega)
  have ht : ∀ n ∈ terms, n < 1799 := by decide
  have hmem : m ∉ terms := by
    intro hin
    have := ht m hin
    omega
  rw [original_iff]
  exact ⟨iff_of_false (gap_bad hd) hmem, fun _ => hd, by intro hh; omega⟩

end FactorialGaps
