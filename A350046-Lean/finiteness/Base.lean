import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

namespace FactorialGaps

def E (m p : ℕ) : ℕ := m.factorial.factorization p

def Adj (m p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ q ≤ m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

def Good (m : ℕ) : Prop :=
  2 ≤ m ∧ ∀ p q : ℕ, Adj m p q → E m p - E m q ≤ 1 ∨ (E m p - E m q).Prime

def HasGap (m h : ℕ) : Prop :=
  ∃ p q : ℕ, Adj m p q ∧ 0 < E m p - E m q ∧ 2 * h ∣ E m p - E m q

def terms : List ℕ := [2,3,4,5,6,7,8,9,12,13,15,32,35,162,163]

noncomputable def window (x y : ℝ) : Finset ℕ :=
  (Finset.range (⌊y⌋₊ + 1)).filter (fun p => p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y)

noncomputable def right (x : ℝ) := x + x / (Real.log x)^2

end FactorialGaps

namespace FactorialGaps
theorem gap_bad {m : ℕ} (h : HasGap m 2) : ¬ Good m := by
  rintro ⟨_, hg⟩
  obtain ⟨p, q, ha, hd, hdv⟩ := h
  have lb := Nat.le_of_dvd hd hdv
  rcases hg p q ha with hl | hp
  · omega
  · have he := (hp.dvd_iff_eq (by decide : 2 * 2 ≠ 1)).mp hdv
    rw [he] at hp
    exact (by decide : ¬ Nat.Prime (2 * 2)) hp

theorem mem_window {x y : ℝ} {p : ℕ} :
    p ∈ window x y ↔ p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  simp only [window, Finset.mem_filter, Finset.mem_range]
  exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (Nat.le_floor h.2.2), h⟩⟩

end FactorialGaps
