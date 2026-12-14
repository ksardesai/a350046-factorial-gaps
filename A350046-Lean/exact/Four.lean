import Pigeon

namespace FactorialGaps

/-- Four nearby primes give a gap throughout a block [2 a², 2 p²). -/
theorem fourPrimes
    (m a p q r s : ℕ) (ha : 3000 ≤ a)
    (lo : 2 * a^2 ≤ m) (hi : m < 2 * p^2)
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hs : s.Prime)
    (pq : p < q) (qr : q < r) (rs : r < s)
    (asq : s ≤ a + Nat.sqrt (a - 1)) : HasGap m 2 := by
  let x := Real.sqrt ((m : ℝ) / 2)
  have hm : (m : ℝ) = 2 * x ^ 2 := by
    unfold x
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hax : (a : ℝ) ≤ x := by
    have hlo : 2 * (a : ℝ) ^ 2 ≤ m := by exact_mod_cast lo
    unfold x
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
  have hx : 3000 ≤ x :=
    le_trans (by exact_mod_cast ha : (3000 : ℝ) ≤ a) hax
  have hxp : x < p := by
    have hhi : (m : ℝ) < 2 * (p : ℝ) ^ 2 := by exact_mod_cast hi
    unfold x
    exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (by linarith)
  have hy : (s : ℝ) < x + Real.sqrt x := by
    have h1 : Nat.sqrt (a - 1) ^ 2 < a :=
      (Nat.sqrt_le' _).trans_lt (by omega)
    have h2 : (Nat.sqrt (a - 1) : ℝ) ^ 2 < a := by exact_mod_cast h1
    have h3 : (Nat.sqrt (a - 1) : ℝ) < Real.sqrt x :=
      (Real.lt_sqrt (by positivity)).mpr (h2.trans_le hax)
    have h4 : (s : ℝ) ≤ (a : ℝ) + Nat.sqrt (a - 1) := by exact_mod_cast asq
    exact h4.trans_lt (add_lt_add_of_le_of_lt hax h3)
  apply one_gap hx hm hy
  have pr := pq.trans qr
  have qs := qr.trans rs
  have ps := pq.trans qs
  have hsub : ({p, q, r, s} : Finset ℕ) ⊆ window x s := by
    have hmem : ∀ t : ℕ, t.Prime → p ≤ t → t ≤ s → t ∈ window x s := by
      intro t ht hpt hts
      exact mem_window.mpr ⟨ht, hxp.trans_le (by exact_mod_cast hpt), by exact_mod_cast hts⟩
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact hmem _ hp le_rfl ps.le
    · exact hmem _ hq pq.le qs.le
    · exact hmem _ hr pr.le rs.le
    · exact hmem _ hs ps.le le_rfl
  have hcard : ({p, q, r, s} : Finset ℕ).card = 4 := by
    simp [pq.ne, pr.ne, ps.ne, qr.ne, qs.ne, rs.ne]
  exact hcard ▸ Finset.card_le_card hsub

end FactorialGaps
