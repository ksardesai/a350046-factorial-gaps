import Asymptotic

/-!
# Checking the wording

We also state finiteness with absolute differences in the integers and
"composite" meaning a product of two natural numbers greater than one.
This guards against artifacts of truncated natural subtraction.
-/
namespace FactorialGaps

theorem exponent_order {m p q : ℕ} (ha : Adj m p q) : E m q ≤ E m p := by
  have hp := ha.1
  have hq := ha.2.1
  have hpq := ha.2.2.1
  rw [E, E, Nat.factorization_factorial hp (Nat.lt_succ_of_le (Nat.log_le_self p m)),
    Nat.factorization_factorial hq (Nat.lt_succ_of_le (Nat.log_le_self q m))]
  exact Finset.sum_le_sum fun i _ => Nat.div_le_div_left (Nat.pow_le_pow_left hpq.le i)
    (pow_pos hp.pos i)

theorem no_composite_iff (d : ℕ) :
    (d ≤ 1 ∨ d.Prime) ↔ ¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧ d = a * b := by
  constructor
  · rintro hd ⟨a, b, ha, hb, rfl⟩
    have hlt : a < a * b := by nlinarith
    rcases hd with h | h
    · omega
    · exact (Nat.prime_def_lt'.mp h).2 a ha hlt (dvd_mul_right a b)
  · intro h
    by_cases hd : d ≤ 1
    · exact Or.inl hd
    refine Or.inr (by_contra fun hn => ?_)
    obtain ⟨a, b, ha, hb, he⟩ :=
      (Nat.not_prime_iff_exists_mul_eq (show 2 ≤ d by omega)).mp hn
    have ha' : 1 < a := by
      by_contra he'
      interval_cases a <;> simp at he <;> omega
    have hb' : 1 < b := by
      by_contra he'
      interval_cases b <;> simp at he <;> omega
    exact h ⟨a, b, ha', hb', he.symm⟩

def Original (m : ℕ) : Prop :=
  2 ≤ m ∧ ∀ p q : ℕ,
    p.Prime → q.Prime → p < q → q ≤ m → (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
    ¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧
      Int.natAbs ((m.factorial.factorization p : ℤ) - (m.factorial.factorization q : ℤ)) = a * b

theorem original_iff (m : ℕ) : Original m ↔ Good m := by
  have hgap : ∀ p q, Adj m p q →
      Int.natAbs ((m.factorial.factorization p : ℤ) - (m.factorial.factorization q : ℤ)) =
      E m p - E m q := by
    intro p q ha
    have h := exponent_order ha
    unfold E at *
    omega
  constructor
  · rintro ⟨h, hd⟩
    refine ⟨h, fun p q ha => (no_composite_iff _).mpr ?_⟩
    rw [← hgap p q ha]
    exact hd p q ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  · rintro ⟨h, hd⟩
    refine ⟨h, fun p q hp hq hpq hqm ht => ?_⟩
    have ha : Adj m p q := ⟨hp,hq,hpq,hqm,ht⟩
    rw [hgap p q ha]
    exact (no_composite_iff _).mp (hd p q ha)

/-- Finiteness with the original condition, expressed without natural subtraction. -/
theorem original_finite : {m : ℕ | Original m}.Finite :=
  a350046_finite.subset fun m hm => (original_iff m).mp hm

end FactorialGaps
