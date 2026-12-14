import Statement

/-! Read just the theorem statement below to see the claim without project-specific notation. -/
theorem factorial_exceptions_finite :
    {m : ℕ | 2 ≤ m ∧ ∀ p q : ℕ,
      p.Prime → q.Prime → p < q → q ≤ m →
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
      ¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧
        Int.natAbs ((m.factorial.factorization p : ℤ) -
          (m.factorial.factorization q : ℤ)) = a * b}.Finite :=
  FactorialGaps.original_finite

#check factorial_exceptions_finite
#print axioms factorial_exceptions_finite
