import Exact

/-! The complete list without project-specific notation. -/
theorem factorial_exception_list (m : ℕ) :
    (2 ≤ m ∧ ∀ p q : ℕ,
      p.Prime → q.Prime → p < q → q ≤ m →
      (∀ r : ℕ, p < r → r < q → ¬ r.Prime) →
      ¬ ∃ a b : ℕ, 1 < a ∧ 1 < b ∧
        Int.natAbs ((m.factorial.factorization p : ℤ) -
          (m.factorial.factorization q : ℤ)) = a * b) ↔
    m ∈ [2,3,4,5,6,7,8,9,12,13,15,32,35,162,163] :=
  FactorialGaps.classification m

#check factorial_exception_list
#print axioms factorial_exception_list
