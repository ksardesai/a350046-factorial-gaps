import Base
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Padics.PadicVal.Basic

set_option maxRecDepth 6500
set_option maxHeartbeats 4000000

namespace FactorialGaps
namespace Checked

/- The search routines can stop after a bounded number of steps. The soundness
   lemmas certify every integer strictly below the returned endpoint. -/

/-- Apply one interval expansion for each unit of the iteration budget. -/
def reach (step : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => reach step n (step a)

theorem reach_sound (step : Nat → Nat) (P : Nat → Prop)
    (good : ∀ a m, a ≤ m → m < step a → P m)
    (n a m : Nat) (h₀ : a ≤ m) (h₁ : m < reach step n a) : P m := by
  induction n generalizing a with
  | zero => simp [reach] at h₁; omega
  | succ n ih =>
    by_cases h : m < step a
    · exact good a m h₀ h
    · exact ih (step a) (by omega) h₁


/-- Test a whole interval of possible prime divisors by one gcd. -/
def quick (n : Nat) : Bool :=
  if n ≤ 10 then decide n.Prime
  else if n ≤ 100 then n.gcd (Nat.factorial 10) == 1
  else if n ≤ 10000 then n.gcd (Nat.factorial 100) == 1
  else if n ≤ 4040100 then n.gcd (Nat.factorial 2010) == 1
  else decide n.Prime

theorem gcd_prime {k n : Nat} (h : 1 < n) (lo : k < n) (hi : n ≤ k^2) :
    (Nat.gcd n k.factorial == 1) = true ↔ n.Prime := by
  rw [beq_iff_eq]
  change n.Coprime k.factorial ↔ n.Prime
  refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt lo⟩
  by_contra hn
  have hle := Nat.minFac_sq_le_self (by omega : 0 < n) hn
  have hlt := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
  exact (Nat.not_lt_of_ge (hle.trans hi)) (Nat.pow_lt_pow_left hlt (by decide))

@[simp] theorem quick_iff (n : Nat) : quick n = true ↔ n.Prime := by
  unfold quick
  split
  · exact decide_eq_true_iff
  split
  · exact gcd_prime (by omega) (by omega) (by omega)
  split
  · exact gcd_prime (by omega) (by omega) (by omega)
  split
  · exact gcd_prime (by omega) (by omega) (by omega)
  · exact decide_eq_true_iff

def Segment (step : Nat → Nat) (a b : Nat) : Prop :=
  ∀ P : Nat → Prop, (∀ x m, x ≤ m → m < step x → P m) → ∀ m, a ≤ m → m < b → P m

theorem certified {step : Nat → Nat} {a b : Nat}
    (k : Nat) (check : reach step k a = b) : Segment step a b := by
  subst b
  intro P good m lo hi
  exact reach_sound step P good k a m lo hi

theorem glue {step : Nat → Nat} {a b c : Nat}
    (x : Segment step a b) (y : Segment step b c) : Segment step a c := by
  intro P good m lo hi
  by_cases h : m < b
  · exact x P good m lo h
  · exact y P good m (by omega) hi

/-- Return the largest prime at most n, and 0 for n < 2. -/
def prev : Nat → Nat
  | 0 => 0
  | n + 1 => if quick (n + 1) then n + 1 else prev n

theorem prev_le (n : Nat) : prev n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih => rw [prev]; split <;> omega

theorem le_prev {p n : Nat} (hp : p.Prime) (h : p ≤ n) : p ≤ prev n := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [prev, quick_iff]
    split
    · exact h
    · have : p ≠ n + 1 := fun e => by subst p; contradiction
      exact ih (by omega)

theorem prev_prime {p n : Nat} (hp : p.Prime) (h : p ≤ n) : (prev n).Prime := by
  induction n with
  | zero => have : p = 0 := by omega
            subst p; exact hp
  | succ n ih =>
    simp only [prev, quick_iff]
    split
    · assumption
    · have : p ≠ n + 1 := fun e => by subst p; contradiction
      exact ih (by omega)

theorem adjacent_prev {m q : Nat} (hq : q.Prime) (hqm : q ≤ m)
    (hp : (prev (q - 1)).Prime) : Adj m (prev (q - 1)) q := by
  have hq₂ := hq.two_le
  have hle := prev_le (q - 1)
  refine ⟨hp, hq, by omega, hqm, ?_⟩
  intro r h₁ h₂ hr
  have := le_prev (n := q - 1) hr (by omega)
  omega

theorem adj_prev_eq {m p q : Nat} (h : Adj m p q) : prev (q - 1) = p := by
  obtain ⟨hp, _, hpq, _, hnone⟩ := h
  have hle := prev_le (q - 1)
  have hge := le_prev (n := q - 1) hp (by omega)
  have ht := prev_prime (n := q - 1) hp (by omega)
  by_contra hne
  exact hnone _ (by omega) (by omega) ht

/-- Legendre's formula, evaluated without ever forming a factorial. -/
def value (m p : Nat) : Nat :=
  if _h : 1 < p ∧ p ≤ m then m/p + value (m/p) p else 0
termination_by m
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem E_eq (m : Nat) {p : Nat} (hp : p.Prime) : E m p = value m p := by
  have : Fact p.Prime := ⟨hp⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [value]
    split
    · rename_i h
      rw [← ih (m / p) (Nat.div_lt_self (by omega) hp.one_lt), E, E,
          ← Nat.multiplicity_eq_factorization hp, ← Nat.multiplicity_eq_factorization hp,
          ← multiplicity_mul_div_factorial (p := p) m, multiplicity_factorial_mul, Nat.add_comm]
    · exact Nat.factorization_factorial_eq_zero_of_lt (by have := hp.one_lt; omega)

theorem E_mono {a b : Nat} (p : Nat) (hab : a ≤ b) : E a p ≤ E b p :=
  (Nat.factorization_le_iff_dvd a.factorial_ne_zero b.factorial_ne_zero).mpr
    (Nat.factorial_dvd_factorial hab) p

/-- Check a property once for each possible larger prime q. -/
def allGaps (m b : Nat) (P : Nat → Prop) : Prop :=
  ∀ q ∈ List.range (min (m + 1) b), quick q → quick (prev (q - 1)) →
    P (value m (prev (q - 1)) - value m q)

instance (m b : Nat) (P : Nat → Prop) [DecidablePred P] : Decidable (allGaps m b P) := by
  unfold allGaps
  infer_instance

theorem allGaps_iff (m b : Nat) (P : Nat → Prop) :
    allGaps m b P ↔ ∀ p q, Adj m p q → q < b → P (E m p - E m q) := by
  simp only [allGaps, quick_iff]
  constructor
  · intro test p q h hb
    have hp := h.1
    have hq := h.2.1
    have hqm := h.2.2.2.1
    specialize test q (List.mem_range.mpr (by omega)) hq
    rw [adj_prev_eq h] at test
    rw [E_eq m hp, E_eq m hq]
    exact test hp
  · intro h q hq hq' hp
    have hqm := List.mem_range.mp hq
    have test := h _ _ (adjacent_prev hq' (by omega) hp) (by omega)
    rwa [E_eq m hp, E_eq m hq'] at test

/-- For integers outside the claimed list, a bad gap among the first
    six primes suffices. For every claimed member we test all primes. -/
theorem small_table : ∀ m ∈ List.range 1799,
    (2 ≤ m ∧ allGaps m (if m ∈ terms then m+1 else 14) (fun d => d ≤ 1 ∨ quick d)) ↔ m ∈ terms := by
  decide +kernel

theorem small {m : Nat} (hm : m < 1799) : Good m ↔ m ∈ terms := by
  have test := small_table m (List.mem_range.mpr hm)
  simp only [allGaps_iff, quick_iff] at test
  constructor
  · rintro ⟨h₂, hg⟩
    exact test.mp ⟨h₂, fun p q ha _ => hg p q ha⟩
  · intro h
    obtain ⟨h₂, hg⟩ := test.mpr h
    rw [ite_eq_left h] at hg
    exact ⟨h₂, fun p q ha => hg p q ha (Nat.lt_succ_of_le ha.2.2.2.1)⟩

theorem last_exception : ¬ HasGap 1798 2 := by
  have test : allGaps 1798 1799 (fun d => ¬ (0 < d ∧ 4 ∣ d)) := by decide +kernel
  rw [allGaps_iff] at test
  rintro ⟨p, q, h, hd, hdiv⟩
  exact test p q h (Nat.lt_succ_of_le h.2.2.2.1) ⟨hd, hdiv⟩

/-- Use the next multiple of either prime as the exclusive upper endpoint. -/
def endpoint (a q : Nat) : Nat :=
  let p := prev (q - 1)
  a + min (p - a % p) (q - a % q)

/-- Verify adjacency and the gap, then verify that neither exponent
    changes anywhere in the block by comparing values at its two ends. -/
def valid (a q : Nat) : Prop :=
  let p := prev (q - 1)
  let d := value a p - value a q
  let z := endpoint a q - 1
  quick p ∧ quick q ∧ q ≤ a ∧ 0 < d ∧ d % 4 = 0 ∧
    value a p = value z p ∧ value a q = value z q

instance (a q : Nat) : Decidable (valid a q) := by
  unfold valid
  infer_instance

theorem constant_value {a b m p : Nat} (hp : p.Prime) (h₀ : a ≤ m) (h₁ : m < b)
    (he : value a p = value (b - 1) p) : E m p = value a p := by
  rw [← E_eq a hp, ← E_eq (b - 1) hp] at he
  rw [← E_eq a hp]
  apply Nat.le_antisymm _ (E_mono p h₀)
  exact (E_mono p (show m ≤ b - 1 by omega)).trans he.ge

theorem valid_sound {a q m : Nat} (hv : valid a q) (h₀ : a ≤ m)
    (h₁ : m < endpoint a q) : HasGap m 2 := by
  simp only [valid, quick_iff, ← Nat.dvd_iff_mod_eq_zero] at hv
  obtain ⟨hp, hq, hqa, hd, hdiv, he₁, he₂⟩ := hv
  refine ⟨_, q, adjacent_prev hq (hqa.trans h₀) hp, ?_⟩
  rw [constant_value hp h₀ h₁ he₁, constant_value hq h₀ h₁ he₂]
  exact ⟨hd, hdiv⟩

def search (a : Nat) : Nat → Nat → Nat
  | 0, _ => a
  | k + 1, q => if valid a q then endpoint a q else search a k (prev (q - 1))

theorem search_sound {a m : Nat} (n q : Nat) (h₀ : a ≤ m) (h₁ : m < search a n q) :
    HasGap m 2 := by
  induction n generalizing q with
  | zero => simp [search] at h₁; omega
  | succ k ih =>
    rw [search] at h₁
    split at h₁
    · exact valid_sound (by assumption) h₀ h₁
    · exact ih _ h₁

def jump (a : Nat) : Nat := search a 1200 (prev (Nat.sqrt (4 * a)))

/- Each line certifies one batch independently, bounding peak kernel memory. -/
private theorem j0 : Segment jump 1799 4980 := certified 160 (by decide +kernel)
private theorem j1 : Segment jump 4980 9951 := certified 160 (by decide +kernel)
private theorem j2 : Segment jump 9951 19873 := certified 160 (by decide +kernel)
private theorem j3 : Segment jump 19873 36455 := certified 160 (by decide +kernel)
private theorem j4 : Segment jump 36455 53389 := certified 160 (by decide +kernel)
private theorem j5 : Segment jump 53389 70253 := certified 160 (by decide +kernel)
private theorem j6 : Segment jump 70253 99348 := certified 160 (by decide +kernel)
private theorem j7 : Segment jump 99348 128093 := certified 160 (by decide +kernel)
private theorem j8 : Segment jump 128093 173279 := certified 160 (by decide +kernel)
private theorem j9 : Segment jump 173279 231564 := certified 160 (by decide +kernel)
private theorem j10 : Segment jump 231564 288574 := certified 160 (by decide +kernel)
private theorem j11 : Segment jump 288574 341971 := certified 160 (by decide +kernel)
private theorem j12 : Segment jump 341971 385143 := certified 160 (by decide +kernel)
private theorem j13 : Segment jump 385143 433427 := certified 160 (by decide +kernel)
private theorem j14 : Segment jump 433427 492410 := certified 160 (by decide +kernel)
private theorem j15 : Segment jump 492410 573690 := certified 160 (by decide +kernel)
private theorem j16 : Segment jump 573690 638137 := certified 160 (by decide +kernel)
private theorem j17 : Segment jump 638137 732929 := certified 160 (by decide +kernel)
private theorem j18 : Segment jump 732929 826740 := certified 160 (by decide +kernel)
private theorem j19 : Segment jump 826740 906359 := certified 160 (by decide +kernel)
private theorem j20 : Segment jump 906359 1024639 := certified 160 (by decide +kernel)
private theorem j21 : Segment jump 1024639 1126442 := certified 160 (by decide +kernel)
private theorem j22 : Segment jump 1126442 1246670 := certified 160 (by decide +kernel)
private theorem j23 : Segment jump 1246670 1382114 := certified 160 (by decide +kernel)
private theorem j24 : Segment jump 1382114 1493923 := certified 160 (by decide +kernel)
private theorem j25 : Segment jump 1493923 1629453 := certified 160 (by decide +kernel)
private theorem j26 : Segment jump 1629453 1776137 := certified 160 (by decide +kernel)
private theorem j27 : Segment jump 1776137 1950839 := certified 160 (by decide +kernel)
private theorem j28 : Segment jump 1950839 2113418 := certified 160 (by decide +kernel)
private theorem j29 : Segment jump 2113418 2291528 := certified 160 (by decide +kernel)
private theorem j30 : Segment jump 2291528 2445084 := certified 160 (by decide +kernel)
private theorem j31 : Segment jump 2445084 2636056 := certified 160 (by decide +kernel)
private theorem j32 : Segment jump 2636056 2757964 := certified 160 (by decide +kernel)
private theorem j33 : Segment jump 2757964 2871218 := certified 160 (by decide +kernel)
private theorem j34 : Segment jump 2871218 3104179 := certified 160 (by decide +kernel)
private theorem j35 : Segment jump 3104179 3286296 := certified 160 (by decide +kernel)
private theorem j36 : Segment jump 3286296 3530067 := certified 160 (by decide +kernel)
private theorem j37 : Segment jump 3530067 3746365 := certified 160 (by decide +kernel)
private theorem j38 : Segment jump 3746365 3939557 := certified 160 (by decide +kernel)
private theorem j39 : Segment jump 3939557 4150311 := certified 160 (by decide +kernel)
private theorem j40 : Segment jump 4150311 4412699 := certified 160 (by decide +kernel)
private theorem j41 : Segment jump 4412699 4633097 := certified 160 (by decide +kernel)
private theorem j42 : Segment jump 4633097 4884641 := certified 160 (by decide +kernel)
private theorem j43 : Segment jump 4884641 5126257 := certified 160 (by decide +kernel)
private theorem j44 : Segment jump 5126257 5390113 := certified 160 (by decide +kernel)
private theorem j45 : Segment jump 5390113 5711556 := certified 160 (by decide +kernel)
private theorem j46 : Segment jump 5711556 5882533 := certified 160 (by decide +kernel)
private theorem j47 : Segment jump 5882533 6169187 := certified 160 (by decide +kernel)
private theorem j48 : Segment jump 6169187 6531169 := certified 160 (by decide +kernel)
private theorem j49 : Segment jump 6531169 6822462 := certified 160 (by decide +kernel)
private theorem j50 : Segment jump 6822462 7060697 := certified 160 (by decide +kernel)
private theorem j51 : Segment jump 7060697 7345065 := certified 160 (by decide +kernel)
private theorem j52 : Segment jump 7345065 7659751 := certified 160 (by decide +kernel)
private theorem j53 : Segment jump 7659751 7978357 := certified 160 (by decide +kernel)
private theorem j54 : Segment jump 7978357 8408445 := certified 160 (by decide +kernel)
private theorem j55 : Segment jump 8408445 8737848 := certified 160 (by decide +kernel)
private theorem j56 : Segment jump 8737848 9097907 := certified 160 (by decide +kernel)
private theorem j57 : Segment jump 9097907 9370022 := certified 160 (by decide +kernel)
private theorem j58 : Segment jump 9370022 9682932 := certified 160 (by decide +kernel)
private theorem j59 : Segment jump 9682932 9952384 := certified 160 (by decide +kernel)
private theorem j60 : Segment jump 9952384 10262972 := certified 160 (by decide +kernel)
private theorem j61 : Segment jump 10262972 10575708 := certified 160 (by decide +kernel)
private theorem j62 : Segment jump 10575708 10831381 := certified 160 (by decide +kernel)
private theorem j63 : Segment jump 10831381 11282900 := certified 160 (by decide +kernel)
private theorem j64 : Segment jump 11282900 11787043 := certified 160 (by decide +kernel)
private theorem j65 : Segment jump 11787043 12323978 := certified 160 (by decide +kernel)
private theorem j66 : Segment jump 12323978 12730828 := certified 160 (by decide +kernel)
private theorem j67 : Segment jump 12730828 13088398 := certified 160 (by decide +kernel)
private theorem j68 : Segment jump 13088398 13411886 := certified 160 (by decide +kernel)
private theorem j69 : Segment jump 13411886 13884624 := certified 160 (by decide +kernel)
private theorem j70 : Segment jump 13884624 14472051 := certified 160 (by decide +kernel)
private theorem j71 : Segment jump 14472051 14856371 := certified 160 (by decide +kernel)
private theorem j72 : Segment jump 14856371 15188653 := certified 160 (by decide +kernel)
private theorem j73 : Segment jump 15188653 15616945 := certified 160 (by decide +kernel)
private theorem j74 : Segment jump 15616945 16034845 := certified 160 (by decide +kernel)
private theorem j75 : Segment jump 16034845 16649419 := certified 160 (by decide +kernel)
private theorem j76 : Segment jump 16649419 17113617 := certified 160 (by decide +kernel)
private theorem j77 : Segment jump 17113617 17537989 := certified 160 (by decide +kernel)
private theorem j78 : Segment jump 17537989 17966146 := certified 160 (by decide +kernel)
private theorem j79 : Segment jump 17966146 18001626 := certified 13 (by decide +kernel)

theorem jump_segments : Segment jump 1799 18001626 :=
  (glue (glue (glue (glue (glue (glue (glue j0 j1) (glue j2 j3)) (glue (glue j4 j5) (glue j6 j7))) (glue (glue (glue j8 j9) (glue j10 j11)) (glue (glue j12 j13) (glue j14 j15))))
  (glue (glue (glue (glue j16 j17) (glue j18 j19)) (glue (glue j20 j21) (glue j22 j23))) (glue (glue (glue j24 j25) (glue j26 j27)) (glue (glue j28 j29) (glue j30 j31)))))
  (glue (glue (glue (glue (glue j32 j33) (glue j34 j35)) (glue (glue j36 j37) (glue j38 j39))) (glue (glue (glue j40 j41) (glue j42 j43)) (glue (glue j44 j45) (glue j46 j47))))
  (glue (glue (glue (glue j48 j49) (glue j50 j51)) (glue (glue j52 j53) (glue j54 j55))) (glue (glue (glue j56 j57) (glue j58 j59)) (glue (glue j60 j61) (glue j62 j63))))))
  (glue (glue (glue (glue j64 j65) (glue j66 j67)) (glue (glue j68 j69) (glue j70 j71))) (glue (glue (glue j72 j73) (glue j74 j75)) (glue (glue j76 j77) (glue j78 j79)))))

theorem mid {m : Nat} (lo : 1799 ≤ m) (hi : m < 2 * 3000 ^ 2) : HasGap m 2 :=
  jump_segments (fun t => HasGap t 2)
    (fun _ _ hl hu => search_sound _ _ hl hu) m lo (by omega)

/-- At each block, take the four largest primes at most a + ⌊√(a-1)⌋.
    All four remain in range up to the smallest of these primes. -/
def block (z : Nat) : Nat :=
  let a := Nat.sqrt (z / 2)
  let s := prev (a + Nat.sqrt (a - 1))
  let r := prev (s - 1)
  let q := prev (r - 1)
  let p := prev (q - 1)
  if 3000 ≤ a ∧ 2 * a^2 ≤ z ∧ quick p ∧ quick q ∧ quick r ∧ quick s ∧
     p < q ∧ q < r ∧ r < s ∧ s ≤ a + Nat.sqrt (a - 1)
    then 2 * p^2 else z

def FourCondition : Prop := ∀ m a p q r s : Nat, 3000 ≤ a → 2 * a^2 ≤ m → m < 2 * p^2 →
  p.Prime → q.Prime → r.Prime → s.Prime → p < q → q < r → r < s →
  s ≤ a + Nat.sqrt (a - 1) → HasGap m 2

theorem block_sound (four : FourCondition) (z m : Nat)
    (h₀ : z ≤ m) (h₁ : m < block z) : HasGap m 2 := by
  unfold block at h₁
  simp only [quick_iff] at h₁
  split at h₁
  · rename_i h
    obtain ⟨ha, hlo, hp, hq, hr, hs, hpq, hqr, hrs, hu⟩ := h
    exact four m _ _ _ _ _ ha (hlo.trans h₀) h₁ hp hq hr hs hpq hqr hrs hu
  · omega

/- Each line certifies one batch independently, bounding peak kernel memory. -/
private theorem b0 : Segment block 18000000 125991938 := certified 128 (by decide +kernel)
private theorem b1 : Segment block 125991938 640175762 := certified 128 (by decide +kernel)
private theorem b2 : Segment block 640175762 2176284338 := certified 128 (by decide +kernel)
private theorem b3 : Segment block 2176284338 5938974098 := certified 128 (by decide +kernel)
private theorem b4 : Segment block 5938974098 13685527682 := certified 128 (by decide +kernel)
private theorem b5 : Segment block 13685527682 27721176722 := certified 128 (by decide +kernel)
private theorem b6 : Segment block 27721176722 51066327362 := certified 128 (by decide +kernel)
private theorem b7 : Segment block 51066327362 87108875618 := certified 128 (by decide +kernel)
private theorem b8 : Segment block 87108875618 140192538098 := certified 128 (by decide +kernel)
private theorem b9 : Segment block 140192538098 215597237858 := certified 128 (by decide +kernel)
private theorem b10 : Segment block 215597237858 318754813682 := certified 128 (by decide +kernel)
private theorem b11 : Segment block 318754813682 455743229762 := certified 128 (by decide +kernel)
private theorem b12 : Segment block 455743229762 634877431778 := certified 128 (by decide +kernel)
private theorem b13 : Segment block 634877431778 862254999218 := certified 128 (by decide +kernel)
private theorem b14 : Segment block 862254999218 1146833922098 := certified 128 (by decide +kernel)
private theorem b15 : Segment block 1146833922098 1498308596738 := certified 128 (by decide +kernel)
private theorem b16 : Segment block 1498308596738 1926437169938 := certified 128 (by decide +kernel)
private theorem b17 : Segment block 1926437169938 2444972493842 := certified 128 (by decide +kernel)
private theorem b18 : Segment block 2444972493842 3059759111378 := certified 128 (by decide +kernel)
private theorem b19 : Segment block 3059759111378 3787638195842 := certified 128 (by decide +kernel)
private theorem b20 : Segment block 3787638195842 4644231549602 := certified 128 (by decide +kernel)
private theorem b21 : Segment block 4644231549602 5636987345138 := certified 128 (by decide +kernel)
private theorem b22 : Segment block 5636987345138 6783813548738 := certified 128 (by decide +kernel)
private theorem b23 : Segment block 6783813548738 8096746742498 := certified 128 (by decide +kernel)
private theorem b24 : Segment block 8096746742498 9598148962082 := certified 128 (by decide +kernel)
private theorem b25 : Segment block 9598148962082 11301750805298 := certified 128 (by decide +kernel)
private theorem b26 : Segment block 11301750805298 13220832742658 := certified 128 (by decide +kernel)
private theorem b27 : Segment block 13220832742658 15379268748722 := certified 128 (by decide +kernel)
private theorem b28 : Segment block 15379268748722 17795014942322 := certified 128 (by decide +kernel)
private theorem b29 : Segment block 17795014942322 20481907244402 := certified 128 (by decide +kernel)
private theorem b30 : Segment block 20481907244402 23470032521762 := certified 128 (by decide +kernel)
private theorem b31 : Segment block 23470032521762 26771161588322 := certified 128 (by decide +kernel)
private theorem b32 : Segment block 26771161588322 30416271714242 := certified 128 (by decide +kernel)
private theorem b33 : Segment block 30416271714242 32029814941538 := certified 53 (by decide +kernel)

theorem block_segments : Segment block 18000000 32029814941538 :=
  (glue (glue (glue (glue (glue (glue b0 b1) (glue b2 b3)) (glue (glue b4 b5) (glue b6 b7))) (glue (glue (glue b8 b9) (glue b10 b11)) (glue (glue b12 b13) (glue b14 b15))))
  (glue (glue (glue (glue b16 b17) (glue b18 b19)) (glue (glue b20 b21) (glue b22 b23))) (glue (glue (glue b24 b25) (glue b26 b27)) (glue (glue b28 b29) (glue b30 b31))))) (glue b32 b33))

theorem upper (four : FourCondition) {m : Nat} (lo : 2 * 3000 ^ 2 ≤ m)
    (hi : m < 2 * 4000000 ^ 2) : HasGap m 2 :=
  block_segments (fun t => HasGap t 2) (block_sound four) m lo (by omega)

end Checked

theorem finite_result (four : Checked.FourCondition) (m : ℕ) (hm : m < 2 * 4000000^2) :
    (Good m ↔ m ∈ terms) ∧ (1799 ≤ m → HasGap m 2) ∧ (m = 1798 → ¬ HasGap m 2) := by
  have forced : 1799 ≤ m → HasGap m 2 := by
    intro lo
    by_cases h : m < 2 * 3000 ^ 2
    · exact Checked.mid lo h
    · exact Checked.upper four (by omega) hm
  refine ⟨?_, forced, fun h => h.symm ▸ Checked.last_exception⟩
  by_cases h : m < 1799
  · exact Checked.small h
  · have hbad := gap_bad (forced (by omega))
    have ht : ∀ n ∈ terms, n < 1799 := by decide
    have hmem : m ∉ terms := fun him => h (ht m him)
    exact iff_of_false hbad hmem

end FactorialGaps
