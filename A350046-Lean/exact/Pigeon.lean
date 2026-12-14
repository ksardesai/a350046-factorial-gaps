import Collision

/-!
A run is a set of at least r+1 consecutive primes, not merely a collection
of r unrelated pairs. Every successive difference is positive and divisible by 2h.
-/
namespace FactorialGaps

def HasRun (m h r : ℕ) : Prop :=
  ∃ S : Finset ℕ, r < S.card ∧ (∀ p ∈ S, p.Prime ∧ p ≤ m) ∧
    (∀ p ∈ S, ∀ q ∈ S, ∀ t : ℕ, t.Prime → p < t → t < q → t ∈ S) ∧
    (∀ p ∈ S, ∀ q ∈ S, Adj m p q →
      0 < E m p - E m q ∧ 2 * h ∣ E m p - E m q)

theorem HasRun.gap {m h r : ℕ} (run : HasRun m h r) (hr : 1 ≤ r) : HasGap m h := by
  obtain ⟨s, hc, hpr, hcl, hdiff⟩ := run
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  let p := s.min' hs
  have hp : p ∈ s := s.min'_mem hs
  have he : (s.erase p).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hp]
    omega
  let q := (s.erase p).min' he
  have hqe : q ∈ s.erase p := (s.erase p).min'_mem he
  obtain ⟨hne, hq⟩ := Finset.mem_erase.mp hqe
  have hpq : p < q := lt_of_le_of_ne (s.min'_le _ hq) (Ne.symm hne)
  have hadj : Adj m p q := by
    refine ⟨(hpr p hp).1, (hpr q hq).1, hpq, (hpr q hq).2, ?_⟩
    intro t hpt htq ht
    have ht' := hcl p hp q hq t ht hpt htq
    have hqt : q ≤ t := (s.erase p).min'_le t (Finset.mem_erase.mpr ⟨hpt.ne', ht'⟩)
    omega
  exact ⟨p, q, hadj, hdiff p hp q hq hadj⟩

private theorem card_scores {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (k : ℕ) :
    ((Finset.Icc (k + ⌊a⌋₊) (k + ⌊a + B⌋₊)).card : ℝ) < 2 + B := by
  have : ⌊a⌋₊ ≤ ⌊a + B⌋₊ := Nat.floor_mono (by linarith)
  rw [Nat.card_Icc, Nat.cast_sub (by omega)]
  push_cast
  linarith [Nat.floor_le (show 0 ≤ a+B by linarith), Nat.lt_floor_add_one a]

theorem run_of_count {m h r : ℕ} {x y B : ℝ}
    (hx : (h:ℝ) ≤ x) (hh : 2 ≤ h) (hr : 1 ≤ r) (hm : (m:ℝ) = h * x^2)
    (hb : 0 ≤ B)
    (hw : ∀ p ∈ window x y, ((h:ℝ)-1)*(p:ℝ)^2 ≤ (h:ℝ)*x^2 ∧
      (h:ℝ)*((p:ℝ)-x)^2 / p ≤ B)
    (hn : (r:ℝ) * (2+B) ≤ ((window x y).card:ℝ)) : HasRun m h r := by
  let f := fun p => E m p + h * p
  let V := Finset.Icc (h-1 + ⌊2*(h:ℝ)*x⌋₊) (h-1 + ⌊2*(h:ℝ)*x+B⌋₊)
  have hx0 : 0 ≤ x := (Nat.cast_nonneg h).trans hx
  have hh' : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hbound : ∀ p ∈ window x y, ((h:ℝ)-1)*(p:ℝ)^2 ≤ m := by
    intro p hp
    rw [hm]; exact (hw p hp).1
  have hf : ∀ p ∈ window x y, f p ∈ V := by
    intro p hp
    obtain ⟨ph,hp',_⟩ := mem_window.mp hp
    exact score_bounds hx hh hm ph hp' (hbound p hp) (hw p hp).2
  have hcount : V.card * r < (window x y).card := by
    have hv : (V.card : ℝ) < 2 + B := card_scores (by positivity) hb _
    have hr' : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hlt := (mul_lt_mul_of_pos_left hv hr').trans_le hn
    rw [mul_comm] at hlt
    exact_mod_cast hlt
  obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hcount
  let S := (window x y).filter (fun p => f p = k)
  have hd : ∀ p ∈ S, p.Prime ∧ p ≤ m := by
    intro p hp
    have hpw := (Finset.mem_filter.mp hp).1
    have hpp := (mem_window.mp hpw).1
    have hs : (p:ℝ)^2 ≤ m := by
      apply le_trans _ (hbound p hpw)
      have h : (1:ℝ) ≤ (h:ℝ)-1 := by linarith
      exact le_mul_of_one_le_left (sq_nonneg _) h
    exact ⟨hpp, (Nat.le_self_pow (by decide : 2 ≠ 0) p).trans (by exact_mod_cast hs)⟩
  refine ⟨S, hk, hd, ?_, ?_⟩
  · intro p hp q hq t ht hpt htq
    obtain ⟨hpw, kep⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqw, keq⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpr,hxp,_⟩ := mem_window.mp hpw
    obtain ⟨hqr,_,hqy⟩ := mem_window.mp hqw
    have hxt : x < (t:ℝ) := hxp.trans (by exact_mod_cast hpt)
    have hty : (t:ℝ) ≤ y := (show (t:ℝ) < q by exact_mod_cast htq).le.trans hqy
    have htw := mem_window.mpr ⟨ht,hxt,hty⟩
    have hl : f p ≤ f t := score_mono hx hh hm hpr ht hxp hpt.le (hbound t htw)
    have hu : f t ≤ f q := score_mono hx hh hm ht hqr hxt htq.le (hbound q hqw)
    exact Finset.mem_filter.mpr ⟨htw, le_antisymm (hu.trans_eq keq) (kep.symm.trans_le hl)⟩
  · intro p hp q hq hadj
    obtain ⟨hpw, kep⟩ := Finset.mem_filter.mp hp
    have kp : 2 < p := by
      have hp' := (hh'.trans hx).trans_lt (mem_window.mp hpw).2.1
      exact_mod_cast hp'
    exact equal_gap hh kp hadj (kep.trans (Finset.mem_filter.mp hq).2.symm)

/-- Four primes in a short interval suffice, whether or not they were consecutive. -/
theorem one_gap {x y : ℝ} {m : ℕ} (hx : 3000 ≤ x) (hm : (m:ℝ) = 2*x^2)
    (hy : y < x + Real.sqrt x) (hn : 4 ≤ (window x y).card) : HasGap m 2 := by
  apply HasRun.gap (r := 1) _ le_rfl
  apply run_of_count (x := x) (y := y) (B := 2) (by norm_num; linarith) le_rfl le_rfl
    (by norm_num; exact hm) (by norm_num)
  · intro p hp
    obtain ⟨_,hxp,hpy⟩ := mem_window.mp hp
    norm_num
    exact close_bounds hx hxp (hpy.trans_lt hy)
  · norm_num
    exact_mod_cast hn

end FactorialGaps
