import Bridge
import BoundSolution

/-!
This proof of the exact classification uses Schoenfeld's bound via
the pinned GRH and SchoenfeldRH projects. It has no estimate as a premise.
-/
namespace FactorialGaps

theorem classification (m : ℕ) :
    Original m ↔ m ∈ [2,3,4,5,6,7,8,9,12,13,15,32,35,162,163] :=
  (exact_of_schoenfeld schoenfeld_strict_bound m).1

theorem exact_set :
    {m : ℕ | Original m} = (↑terms.toFinset : Set ℕ) := by
  ext m
  simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, terms] using classification m

theorem fifteen : {m : ℕ | Original m}.ncard = 15 := by
  rw [exact_set, Set.ncard_coe_finset]
  decide

theorem sharp : IsLeast {N : ℕ | ∀ m ≥ N, HasGap m 2} 1799 := by
  refine ⟨fun m hm => (exact_of_schoenfeld schoenfeld_strict_bound m).2.1 hm, ?_⟩
  intro n hn
  by_contra h
  exact (exact_of_schoenfeld schoenfeld_strict_bound 1798).2.2 rfl
    (hn 1798 (by omega))

end FactorialGaps
