import Base

namespace FactorialGaps

/-! # Local arithmetic of the factorial exponents

On the interval used for the pigeonhole argument, prime squares contribute
a constant and higher powers contribute zero. The remaining floor, tilted
by h p, grows slowly and monotonically to the right of its minimum.
-/

/-- Legendre's formula has just two nonzero summands in this range. -/
private theorem exponent_formula {m h p : ℕ} {x : ℝ}
    (hx : (h : ℝ) ≤ x) (hh : 2 ≤ h) (hm : (m : ℝ) = h * x ^ 2)
    (hp : p.Prime) (hxp : x < p) (hp2 : ((h : ℝ) - 1) * (p : ℝ) ^ 2 ≤ m) :
    E m p = m / p + (h - 1) := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hx0 : 0 < x := by linarith
  have hp0 : (0 : ℝ) < p := hx0.trans hxp
  have hm2 : (m : ℝ) < h * (p : ℝ) ^ 2 := by
    rw [hm]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by linarith)
  have hm3 : (m : ℝ) < (p : ℝ) ^ 3 := by
    calc
      (m : ℝ) < h * (p : ℝ) ^ 2 := hm2
      _ < (p : ℝ) * (p : ℝ) ^ 2 := mul_lt_mul_of_pos_right (hx.trans_lt hxp) (by positivity)
      _ = (p : ℝ) ^ 3 := by ring
  have hcube : m < p ^ 3 := by exact_mod_cast hm3
  have hquot : m / p ^ 2 = h - 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [← Nat.cast_le (α := ℝ), Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one,
        Nat.cast_pow]
      exact hp2
    · rw [Nat.sub_add_cancel (by omega)]
      exact_mod_cast hm2
  have hlog : Nat.log p m < 3 := Nat.log_lt_of_lt_pow' (by decide) hcube
  rw [E, Nat.factorization_factorial hp hlog, show Finset.Ico 1 3 = ({1, 2} : Finset ℕ) by decide]
  simp [hquot]

/-- Complete the square in the exponent after adding h p. -/
private theorem score_formula {m h p : ℕ} {x : ℝ}
    (hx : (h : ℝ) ≤ x) (hh : 2 ≤ h) (hm : (m : ℝ) = h * x ^ 2)
    (hp : p.Prime) (hxp : x < p) (hp2 : ((h : ℝ) - 1) * (p : ℝ) ^ 2 ≤ m) :
    E m p + h * p = h - 1 + ⌊2 * (h : ℝ) * x + h * (p - x) ^ 2 / p⌋₊ := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hid : 2 * (h : ℝ) * x + h * (p - x) ^ 2 / p = (m : ℝ) / p + ↑(h * p) := by
    push_cast
    rw [hm]
    field_simp
    ring
  rw [exponent_formula hx hh hm hp hxp hp2, hid,
    Nat.floor_add_natCast (by positivity), Nat.floor_div_eq_div]
  omega

/-- A common integer interval containing all values with error at most B. -/
theorem score_bounds {m h p : ℕ} {x B : ℝ}
    (hx : (h : ℝ) ≤ x) (hh : 2 ≤ h) (hm : (m : ℝ) = h * x ^ 2)
    (hp : p.Prime) (hxp : x < p) (hp2 : ((h : ℝ) - 1) * (p : ℝ) ^ 2 ≤ m)
    (hB : (h : ℝ) * (p - x) ^ 2 / p ≤ B) :
    E m p + h * p ∈ Finset.Icc (h - 1 + ⌊2 * (h : ℝ) * x⌋₊)
      (h - 1 + ⌊2 * (h : ℝ) * x + B⌋₊) := by
  rw [score_formula hx hh hm hp hxp hp2, Finset.mem_Icc]
  constructor
  · exact Nat.add_le_add_left (Nat.floor_mono (le_add_of_nonneg_right (by positivity))) _
  · exact Nat.add_le_add_left (Nat.floor_mono (add_le_add_right hB _)) _

/-- The tilted exponent is nondecreasing on the right of the minimum. -/
theorem score_mono {m h p q : ℕ} {x : ℝ}
    (hx : (h : ℝ) ≤ x) (hh : 2 ≤ h) (hm : (m : ℝ) = h * x ^ 2)
    (hp : p.Prime) (hq : q.Prime) (hxp : x < p) (hpq : p ≤ q)
    (hq2 : ((h : ℝ) - 1) * (q : ℝ) ^ 2 ≤ m) :
    E m p + h * p ≤ E m q + h * q := by
  have hh' : (2 : ℝ) ≤ h := by exact_mod_cast hh
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  have hxq := hxp.trans_le hpq'
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hp2 : ((h : ℝ) - 1) * (p : ℝ) ^ 2 ≤ m :=
    le_trans (mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)) hq2
  rw [score_formula hx hh hm hp hxp hp2, score_formula hx hh hm hq hxq hq2]
  apply Nat.add_le_add_left
  apply Nat.floor_mono
  apply add_le_add_right
  rw [div_le_div_iff₀ hp0 hq0]
  have hpq'' : (0 : ℝ) ≤ ↑p * ↑q - x ^ 2 := by
    rw [sq]
    exact sub_nonneg.mpr (mul_le_mul hxp.le hxq.le (by linarith) hp0.le)
  have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) h)
    (mul_nonneg (sub_nonneg.mpr hpq') hpq'')
  linarith only [ht]

/-- The square-root window for h = 2 needs just three integer values. -/
theorem close_bounds {x : ℝ} {p : ℕ} (hx : 3000 ≤ x) (hxp : x < p)
    (hps : (p : ℝ) < x + Real.sqrt x) :
    (p : ℝ) ^ 2 ≤ 2 * x ^ 2 ∧ 2 * ((p : ℝ) - x) ^ 2 / p ≤ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hp0 : (0 : ℝ) < p := hx0.trans_lt hxp
  have hs : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0
  have hs0 := Real.sqrt_nonneg x
  constructor
  · have hsmall : 3 * Real.sqrt x ≤ x := by nlinarith
    have hb : 3 * (p : ℝ) ≤ 4 * x := by linarith
    nlinarith [mul_self_le_mul_self (by positivity) hb]
  · rw [div_le_iff₀ hp0]
    have hsmall : (p : ℝ) - x ≤ Real.sqrt x := by linarith
    nlinarith [mul_self_le_mul_self (sub_nonneg.mpr hxp.le) hsmall]

/-- Equal tilted exponents force a positive gap divisible by twice h. -/
theorem equal_gap {m h p q : ℕ} (hh : 2 ≤ h) (hp : 2 < p) (ha : Adj m p q)
    (he : E m p + h * p = E m q + h * q) :
    0 < E m p - E m q ∧ 2 * h ∣ E m p - E m q := by
  obtain ⟨hp', hq', hpq, _⟩ := ha
  have hop := hp'.odd_of_ne_two hp.ne'
  have hoq := hq'.odd_of_ne_two (hp.trans hpq).ne'
  have hmul : h * p < h * q := Nat.mul_lt_mul_of_pos_left hpq (by omega)
  have heq : E m p - E m q = h * (q - p) := by rw [Nat.mul_sub]; omega
  constructor
  · omega
  · obtain ⟨k, hk⟩ := hoq.tsub_odd hop
    refine ⟨k, ?_⟩
    rw [heq, hk]
    ring

end FactorialGaps
