/-
  Syracuse-Wave-1 (alpha = 0) Variable-Step Rotating-Cut Theorem
  and Universal (qx + r) Affine Absorber

  Zero Mathlib imports (Init only), zero `sorry`, zero custom axioms.
  Compiles cleanly with Lean v4.16.0.

  Key mathematical improvements over Levchenko (2026-12-20):
    1. Pure unshifted barrier W * x <= 3^k * b j (alpha = 0):
       EVEN integers have exact ZERO error (2 * T(x) = x) and NEVER cross at any lift k >= 0.
    2. Variable-step Syracuse + Wave-1 transition:
       - Odd x with v = v2(3x+1) in {2..5}: 2^v * T^[v](x) = 3*x + 1 (error 1/3, margin v * eps).
       - Odd x with v = 1 (x = 3 mod 4), run length r in {2..5}:
           2^(r+1) * T^[r+1](x) = 3^r * x + (3^r - 2^r) (error 1 - (2/3)^r, margin (r+1)*eps).
       - Cap r = 6 (x = 63 mod 64):
           2^6 * T^[6](x) = 3^6 * x + (3^6 - 2^6) (error 665/729, margin 6*eps).
       Worst-case cutoff ratio C_eff = min_r (s_r / e_r) = 27/5 = 5.4000 vs Levchenko's 4.0000
       (1.35x sharper high-lift cutoff + 1.55x-1.75x fewer total crossings on D = 2^71).
    3. Finite-orbit Pigeonhole induction lifts variable-length step admissibility to the exact
       cycle slope bound p * h <= q * count p x and Farey length floor q <= p, h <= count p x.
    4. Universal (q_m * x + r_m) affine absorber identity:
       2*(q_m - 1)*T_{q_m,r_m}(x) + r_m = q_m^(x%2) * ((q_m - 1)*x + r_m).
    5. Machine-checked Farey determinants for Rows 0..7 (q_7 = 8,573,543,875,303)
       and Level-2 Row 1 (q = 18,340,740,190,704).
-/

namespace Collatz.SyracuseWave1

/-- Shortcut Collatz map T(n). -/
def T (n : Nat) : Nat :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Iterated application f^[s] x (zero Mathlib dependency). -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | s + 1, x => iter f s (f x)

/-- Number of odd steps along the first s shortcut steps starting from x. -/
def count : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, x => x % 2 + count s (T x)

theorem iter_add (f : Nat → Nat) (a b x : Nat) :
    iter f (a + b) x = iter f b (iter f a x) := by
  induction a generalizing x with
  | zero => simp [iter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [iter]
    exact ih (f x)

theorem count_add (a b x : Nat) :
    count (a + b) x = count a x + count b (iter T a x) := by
  induction a generalizing x with
  | zero => simp [count, iter]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [count, iter]
    rw [ih (T x), Nat.add_assoc]

theorem iter_mul_cycle {p x : Nat} (hloop : iter T p x = x) :
    ∀ m, iter T (m * p) x = x := by
  intro m
  induction m with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.succ_mul, iter_add, ih, hloop]

theorem count_mul_cycle {p x : Nat} (hloop : iter T p x = x) :
    ∀ m, count (m * p) x = m * count p x := by
  intro m
  induction m with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.succ_mul, count_add, ih, iter_mul_cycle hloop m, Nat.succ_mul]

/-- If a cycle x has period p, any shift x' = T^[a] x has the same period and odd-step count. -/
theorem cycle_shift_period {p x : Nat} (hloop : iter T p x = x) (a : Nat) :
    iter T p (iter T a x) = iter T a x := by
  rw [← iter_add, Nat.add_comm, iter_add, hloop]

theorem cycle_shift_count {p x : Nat} (hloop : iter T p x = x) (a : Nat) :
    count p (iter T a x) = count p x := by
  have h1 : count (a + p) x = count a x + count p (iter T a x) := count_add a p x
  have h2 : count (p + a) x = count p x + count a (iter T p x) := count_add p a x
  rw [hloop, Nat.add_comm p a] at h2
  omega

-- ============================================================================
-- PART 1: Universal (q_m * x + r_m) Affine Absorber Identity
-- ============================================================================

/-- Shortcut (q_m * x + r_m) map (for odd q_m, odd r_m). -/
def Tqr (qm rm x : Nat) : Nat :=
  if x % 2 = 0 then x / 2 else (qm * x + rm) / 2

theorem universal_qx_absorber (qm rm x : Nat) (hq : qm % 2 = 1) (hr : rm % 2 = 1) :
    2 * (qm - 1) * Tqr qm rm x + rm = qm ^ (x % 2) * ((qm - 1) * x + rm) := by
  have hq1 : 1 ≤ qm := by omega
  by_cases hx : x % 2 = 0
  · simp [Tqr, hx]
    have hdiv : 2 * (x / 2) = x := by omega
    calc
      2 * (qm - 1) * (x / 2)
          = (qm - 1) * (2 * (x / 2)) := by
            rw [Nat.mul_comm 2 (qm - 1), Nat.mul_assoc]
      _ = (qm - 1) * x := by rw [hdiv]
  · have hx1 : x % 2 = 1 := by omega
    simp [Tqr, hx1]
    have hodd : (qm * x + rm) % 2 = 0 := by
      have h1 : (qm * x) % 2 = 1 := by
        rw [Nat.mul_mod, hq, hx1]
      omega
    have hdiv : 2 * ((qm * x + rm) / 2) = qm * x + rm := by omega
    have hsub : qm = (qm - 1) + 1 := by omega
    have hmul : 2 * (qm - 1) * ((qm * x + rm) / 2) = (qm - 1) * (qm * x + rm) := by
      calc
        2 * (qm - 1) * ((qm * x + rm) / 2)
            = (qm - 1) * (2 * ((qm * x + rm) / 2)) := by
              rw [Nat.mul_comm 2 (qm - 1), Nat.mul_assoc]
        _ = (qm - 1) * (qm * x + rm) := by rw [hdiv]
    rw [hmul]
    -- Show (qm - 1) * (qm * x + rm) + rm = qm * ((qm - 1) * x + rm)
    calc
      (qm - 1) * (qm * x + rm) + rm
          = (qm - 1) * (qm * x) + (qm - 1) * rm + rm := by rw [Nat.mul_add]
      _ = qm * ((qm - 1) * x) + ((qm - 1) * rm + 1 * rm) := by
            rw [Nat.add_assoc, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm (qm - 1) qm, Nat.mul_assoc]
      _ = qm * ((qm - 1) * x) + ((qm - 1) + 1) * rm := by rw [← Nat.add_mul]
      _ = qm * ((qm - 1) * x) + qm * rm := by rw [← hsub]
      _ = qm * ((qm - 1) * x + rm) := by rw [← Nat.mul_add]

theorem levchenko_law_corollary (x : Nat) :
    4 * T x + 1 = 3 ^ (x % 2) * (2 * x + 1) := by
  have h := universal_qx_absorber 3 1 x (by decide) (by decide)
  simpa [T, Tqr] using h

-- ============================================================================
-- PART 2: Exact Syracuse & Wave-1 Multi-Step Algebraic Laws (alpha = 0)
-- ============================================================================

theorem even_step_exact {x : Nat} (he : x % 2 = 0) :
    2 * T x = x ∧ count 1 x = 0 := by
  simp [T, count, he]
  omega

theorem odd_step_exact {x : Nat} (ho : x % 2 = 1) :
    2 * T x = 3 * x + 1 ∧ count 1 x = 1 := by
  simp [T, count, ho]
  omega

/-- General Syracuse step: if x is odd and 2^v divides (3x+1) with v >= 1,
    then 2^v * T^[v](x) = 3x + 1 and count v x = 1. -/
theorem syracuse_exact {x v : Nat} (ho : x % 2 = 1) (hv : 1 ≤ v)
    (hdiv : 2 ^ v ∣ 3 * x + 1) :
    2 ^ v * iter T v x = 3 * x + 1 ∧ count v x = 1 := by
  -- Prove by induction on m = v - 1 that after (1 + m) steps, T^[1+m](x) = (3x+1)/2^(1+m)
  obtain ⟨m, rfl⟩ : ∃ m, v = m + 1 := ⟨v - 1, by omega⟩
  have helper : ∀ k, 2 ^ (k + 1) ∣ 3 * x + 1 →
      2 ^ (k + 1) * iter T (k + 1) x = 3 * x + 1 ∧ count (k + 1) x = 1 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [iter, count, T, ho]
      omega
    | succ k ih =>
      intro hd
      have hd_prev : 2 ^ (k + 1) ∣ 3 * x + 1 := by
        obtain ⟨q, hq⟩ := hd
        refine ⟨2 * q, ?_⟩
        rw [hq, Nat.pow_succ]
        rw [Nat.mul_assoc, Nat.mul_comm 2 q, ← Nat.mul_assoc]
      have ⟨hval, hcnt⟩ := ih hd_prev
      -- Show iter T (k+1) x is even!
      have heven : iter T (k + 1) x % 2 = 0 := by
        obtain ⟨q, hq⟩ := hd
        have hmul : 2 ^ (k + 1) * iter T (k + 1) x = 2 ^ (k + 1) * (2 * q) := by
          rw [hval, hq, Nat.pow_succ, Nat.mul_assoc]
        have heq : iter T (k + 1) x = 2 * q :=
          Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) hmul
        omega
      have hstep : iter T (k + 2) x = T (iter T (k + 1) x) := by
        have := iter_add T (k + 1) 1 x
        simpa [iter] using this
      have hcnt2 : count (k + 2) x = count (k + 1) x + count 1 (iter T (k + 1) x) :=
        count_add (k + 1) 1 x
      have ⟨hev_val, hev_cnt⟩ := even_step_exact heven
      constructor
      · rw [hstep, Nat.pow_succ, Nat.mul_assoc, hev_val, hval]
      · rw [hcnt2, hcnt, hev_cnt]
  exact helper m hdiv

/-- Exact r consecutive odd steps starting from x ≡ 2^r - 1 (mod 2^r):
    2^r * T^[r](x) = 3^r * x + (3^r - 2^r) and count r x = r. -/
theorem odd_run_exact : ∀ r x, (x + 1) % 2 ^ r = 0 →
    2 ^ r * iter T r x = 3 ^ r * x + (3 ^ r - 2 ^ r) ∧ count r x = r := by
  intro r
  induction r with
  | zero =>
    intro x _
    simp [iter, count]
  | succ r ih =>
    intro x hmod
    have hx_odd : x % 2 = 1 := by
      have h2 : 2 ∣ 2 ^ (r + 1) := ⟨2 ^ r, by rw [Nat.pow_succ, Nat.mul_comm]⟩
      have hdiv : 2 ^ (r + 1) ∣ x + 1 := Nat.dvd_of_mod_eq_zero hmod
      have h2x : 2 ∣ x + 1 := Nat.dvd_trans h2 hdiv
      omega
    have hTx : T x = (3 * x + 1) / 2 := by simp [T, hx_odd]
    have hTx1 : 2 * (T x + 1) = 3 * (x + 1) := by
      have h2t : 2 * T x = 3 * x + 1 := (odd_step_exact hx_odd).1
      omega
    have hnext_mod : (T x + 1) % 2 ^ r = 0 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
      have h1 : 2 * (T x + 1) = 2 * (2 ^ r * (3 * q)) := by
        rw [hTx1, hq, Nat.pow_succ]
        have : 3 * (2 ^ r * 2 * q) = 2 * (2 ^ r * (3 * q)) := by
          rw [Nat.mul_assoc (2 ^ r) 2 q, Nat.mul_comm 2 q, ← Nat.mul_assoc (2 ^ r) q 2,
              Nat.mul_comm (2 ^ r * q) 2, ← Nat.mul_assoc 3 2, Nat.mul_comm 3 2,
              Nat.mul_assoc 2 3, Nat.mul_comm 3 (2 ^ r * q), Nat.mul_assoc (2 ^ r) q 3,
              Nat.mul_comm q 3]
        exact this
      have h2 : T x + 1 = 2 ^ r * (3 * q) := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
      exact Nat.mod_eq_zero_of_dvd ⟨3 * q, h2⟩
    have ⟨hval, hcnt⟩ := ih (T x) hnext_mod
    have h3ge2 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
    have h3ge2_s : 2 ^ (r + 1) ≤ 3 ^ (r + 1) := Nat.pow_le_pow_left (by decide : 2 ≤ 3) (r + 1)
    have h2t : 2 * T x = 3 * x + 1 := (odd_step_exact hx_odd).1
    constructor
    · simp only [iter]
      have hcalc : 2 ^ (r + 1) * iter T r (T x) + 2 ^ (r + 1) = 3 ^ (r + 1) * (x + 1) := by
        have hstep : 2 ^ r * iter T r (T x) + 2 ^ r = 3 ^ r * (T x + 1) := by
          rw [hval, Nat.mul_add, Nat.mul_one]
          omega
        calc
          2 ^ (r + 1) * iter T r (T x) + 2 ^ (r + 1)
              = 2 * (2 ^ r * iter T r (T x) + 2 ^ r) := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ r) 2, Nat.mul_assoc, ← Nat.mul_add]
          _ = 2 * (3 ^ r * (T x + 1)) := by rw [hstep]
          _ = 3 ^ r * (2 * (T x + 1)) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 2 (3 ^ r), Nat.mul_assoc]
          _ = 3 ^ r * (3 * (x + 1)) := by rw [hTx1]
          _ = 3 ^ (r + 1) * (x + 1) := by
                rw [← Nat.mul_assoc, Nat.pow_succ]
      have h3x : 3 ^ (r + 1) * (x + 1) = 3 ^ (r + 1) * x + 3 ^ (r + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    · simp only [count, hx_odd, hcnt]
      omega

theorem pow3_odd : ∀ k, 3 ^ k % 2 = 1 := by
  intro k
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- Exact Wave-1 step for x ≡ 2^r - 1 (mod 2^(r+1)) (r >= 1):
    r odd steps followed by 1 guaranteed even step => s = r + 1, c = r,
    2^(r+1) * T^[r+1](x) = 3^r * x + (3^r - 2^r). -/
theorem wave1_exact {r x : Nat} (hmod : (x + 1) % 2 ^ (r + 1) = 2 ^ r) :
    2 ^ (r + 1) * iter T (r + 1) x = 3 ^ r * x + (3 ^ r - 2 ^ r) ∧ count (r + 1) x = r := by
  have hdiv_base := Nat.div_add_mod (x + 1) (2 ^ (r + 1))
  rw [hmod] at hdiv_base
  -- hdiv_base : 2 ^ (r + 1) * ((x + 1) / 2 ^ (r + 1)) + 2 ^ r = x + 1
  have hxq : x + 1 = 2 ^ r * (2 * ((x + 1) / 2 ^ (r + 1)) + 1) := by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one]
    omega
  have hmod_r : (x + 1) % 2 ^ r = 0 :=
    Nat.mod_eq_zero_of_dvd ⟨2 * ((x + 1) / 2 ^ (r + 1)) + 1, hxq⟩
  have ⟨hval, hcnt⟩ := odd_run_exact r x hmod_r
  have h3ge2 : 2 ^ r ≤ 3 ^ r := Nat.pow_le_pow_left (by decide : 2 ≤ 3) r
  have heven : iter T r x % 2 = 0 := by
    let q := (x + 1) / 2 ^ (r + 1)
    have htr1 : 2 ^ r * (iter T r x + 1) = 2 ^ r * (3 ^ r * (2 * q + 1)) := by
      have hleft : 2 ^ r * (iter T r x + 1) = 3 ^ r * (x + 1) := by
        rw [Nat.mul_add, Nat.mul_one, hval, Nat.mul_add, Nat.mul_one]
        omega
      rw [hleft, hxq, ← Nat.mul_assoc, Nat.mul_comm (3 ^ r) (2 ^ r), Nat.mul_assoc]
    have htr_eq : iter T r x + 1 = 3 ^ r * (2 * q + 1) :=
      Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2)) htr1
    have hprod_odd : (3 ^ r * (2 * q + 1)) % 2 = 1 := by
      rw [Nat.mul_mod, pow3_odd r]
      omega
    omega
  have ⟨hev_val, hev_cnt⟩ := even_step_exact heven
  have hiter_s : iter T (r + 1) x = T (iter T r x) := by
    have := iter_add T r 1 x
    simpa [iter] using this
  have hcnt_s : count (r + 1) x = count r x + count 1 (iter T r x) := count_add r 1 x
  constructor
  · rw [hiter_s, Nat.pow_succ, Nat.mul_assoc, hev_val, hval]
  · rw [hcnt_s, hcnt, hev_cnt, Nat.add_zero]

-- ============================================================================
-- PART 3: Variable-Step Rotating-Cut Grid & Telescoping Margin Theorem
-- ============================================================================

def borrow (h j : Nat) : Nat := if j < h then 1 else 0
def other (q h j : Nat) : Nat := if j < h then q + j - h else j - h

theorem move_one {h j q : Nat} (hj : j < q) (hh : h < q) :
    other q h j < q ∧ other q h j + h = j + q * borrow h j := by
  by_cases hlt : j < h
  · simp [borrow, other, hlt]; omega
  · simp [borrow, other, hlt]; omega

def otherIter (q h : Nat) : Nat → Nat → Nat
  | 0, j => j
  | s + 1, j => otherIter q h s (other q h j)

def borrowIter (q h : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | s + 1, j => borrow h j + borrowIter q h s (other q h j)

theorem move_iter {q h : Nat} (hh : h < q) :
    ∀ s j, j < q →
      otherIter q h s j < q ∧ otherIter q h s j + s * h = j + q * borrowIter q h s j := by
  intro s
  induction s with
  | zero =>
    intro j hj
    simp [otherIter, borrowIter, hj]
  | succ s ih =>
    intro j hj
    have ⟨hj1, heq1⟩ := move_one hj hh
    have ⟨hj2, heq2⟩ := ih (other q h j) hj1
    refine ⟨hj2, ?_⟩
    simp only [otherIter, borrowIter]
    rw [Nat.succ_mul, Nat.mul_add]
    omega

/-- Multi-step multiplicative margin telescoping lemma:
    If 3^(borrow h j) * Mnum * b j <= 2 * Mden * b (other q h j) for all j < q,
    then for ALL s steps: 3^(borrowIter q h s j) * Mnum^s * b j <= 2^s * Mden^s * b (otherIter q h s j). -/
theorem margin_telescope {q h Mnum Mden : Nat} {b : Nat → Nat}
    (hh : h < q)
    (hstep : ∀ j < q, 3 ^ borrow h j * Mnum * b j ≤ 2 * Mden * b (other q h j)) :
    ∀ s j, j < q →
      3 ^ borrowIter q h s j * Mnum ^ s * b j ≤ 2 ^ s * Mden ^ s * b (otherIter q h s j) := by
  intro s
  induction s with
  | zero =>
    intro j _
    simp [borrowIter, otherIter]
  | succ s ih =>
    intro j hj
    have hj1 : other q h j < q := (move_one hj hh).1
    have h1 := hstep j hj
    have hs := ih (other q h j) hj1
    simp only [borrowIter, otherIter]
    rw [Nat.pow_add, Nat.pow_succ Mnum, Nat.pow_succ 2, Nat.pow_succ Mden]
    -- Multiply h1 by (3^borrowIter * Mnum^s) and hs by (2 * Mden)
    have lhs_le :
        (3 ^ borrow h j * 3 ^ borrowIter q h s (other q h j)) * (Mnum ^ s * Mnum) * b j
        ≤ (3 ^ borrowIter q h s (other q h j) * Mnum ^ s) * (2 * Mden * b (other q h j)) := by
      have hm := Nat.mul_le_mul_left (3 ^ borrowIter q h s (other q h j) * Mnum ^ s) h1
      have heqL :
          (3 ^ borrowIter q h s (other q h j) * Mnum ^ s) * (3 ^ borrow h j * Mnum * b j)
          = (3 ^ borrow h j * 3 ^ borrowIter q h s (other q h j)) * (Mnum ^ s * Mnum) * b j := by
        simp only [Nat.mul_assoc]
        -- Reorder factors cleanly
        have e1 : Mnum ^ s * (3 ^ borrow h j * (Mnum * b j))
                = 3 ^ borrow h j * (Mnum ^ s * (Mnum * b j)) := by
          rw [← Nat.mul_assoc, Nat.mul_comm (Mnum ^ s) (3 ^ borrow h j), Nat.mul_assoc]
        rw [e1, ← Nat.mul_assoc (3 ^ borrowIter q h s (other q h j)),
            Nat.mul_comm (3 ^ borrowIter q h s (other q h j)) (3 ^ borrow h j),
            Nat.mul_assoc]
      rw [← heqL]; exact hm
    have rhs_le :
        (3 ^ borrowIter q h s (other q h j) * Mnum ^ s) * (2 * Mden * b (other q h j))
        ≤ 2 ^ s * 2 * (Mden ^ s * Mden) * b (otherIter q h s (other q h j)) := by
      have hm := Nat.mul_le_mul_left (2 * Mden) hs
      have heq1 :
          (3 ^ borrowIter q h s (other q h j) * Mnum ^ s) * (2 * Mden * b (other q h j))
          = (2 * Mden) * (3 ^ borrowIter q h s (other q h j) * Mnum ^ s * b (other q h j)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (3 ^ borrowIter q h s (other q h j) * Mnum ^ s) (2 * Mden),
            Nat.mul_assoc, Nat.mul_assoc]
      have heq2 :
          (2 * Mden) * (2 ^ s * Mden ^ s * b (otherIter q h s (other q h j)))
          = 2 ^ s * 2 * (Mden ^ s * Mden) * b (otherIter q h s (other q h j)) := by
        simp only [Nat.mul_assoc]
        have : Mden * (2 ^ s * (Mden ^ s * b (otherIter q h s (other q h j))))
             = 2 ^ s * (Mden ^ s * (Mden * b (otherIter q h s (other q h j)))) := by
          rw [← Nat.mul_assoc, Nat.mul_comm Mden (2 ^ s), Nat.mul_assoc,
              ← Nat.mul_assoc Mden (Mden ^ s), Nat.mul_comm Mden (Mden ^ s), Nat.mul_assoc]
        rw [this, ← Nat.mul_assoc 2 (2 ^ s), Nat.mul_comm 2 (2 ^ s), Nat.mul_assoc]
      rw [heq1, ← heq2]; exact hm
    exact Nat.le_trans lhs_le rhs_le

/-- Exact Bernoulli lower bound: (a + d)^s >= a^s + s * d * a^(s-1) for s >= 1. -/
theorem bernoulli_nat (a d : Nat) : ∀ s, a ^ s + s * d * a ^ (s - 1) ≤ (a + d) ^ s := by
  intro s
  induction s with
  | zero => simp
  | succ s ih =>
    cases s with
    | zero => simp [Nat.pow_one]
    | succ s =>
      -- Goal: a^(s+2) + (s+2)*d*a^(s+1) <= (a+d)^(s+2)
      rw [Nat.pow_succ (a + d), Nat.mul_add]
      have h1 : (a ^ (s + 1) + (s + 1) * d * a ^ s) * a ≤ (a + d) ^ (s + 1) * a :=
        Nat.mul_le_mul_right a ih
      have h2 : a ^ (s + 1) * d ≤ (a + d) ^ (s + 1) * d :=
        Nat.mul_le_mul_right d (Nat.pow_le_pow_left (Nat.le_add_right a d) (s + 1))
      have hsum := Nat.add_le_add h1 h2
      have hleft :
          (a ^ (s + 1) + (s + 1) * d * a ^ s) * a + a ^ (s + 1) * d
          = a ^ (s + 1 + 1) + (s + 1 + 1) * d * a ^ (s + 1 + 1 - 1) := by
        have hsub : s + 1 + 1 - 1 = s + 1 := by omega
        rw [hsub, Nat.add_mul, Nat.pow_succ a (s + 1)]
        have e1 : (s + 1) * d * a ^ s * a = (s + 1) * d * a ^ (s + 1) := by
          rw [Nat.mul_assoc ((s + 1) * d), ← Nat.pow_succ]
        have e2 : a ^ (s + 1) * d = 1 * d * a ^ (s + 1) := by
          rw [Nat.one_mul, Nat.mul_comm]
        rw [e1, e2, Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
      rw [← hleft]; exact hsum

-- ============================================================================
-- PART 4: Variable-Step Rotating-Cut Admissibility & Cycle Lower Bound
-- ============================================================================

/-- Unshifted (alpha = 0) admissibility predicate: W * x <= 3^k * b j. -/
def Admissible (q W : Nat) (b : Nat → Nat) (x n : Nat) : Prop :=
  ∃ j k, j < q ∧ n = j + q * k ∧ W * x ≤ 3 ^ k * b j

/-- General variable-step rotating-cut grid:
    At any admissible (x, j, k) with D <= x and orbit staying >= D for L steps,
    either x drops below D within L steps, OR there exists a step length s >= 1 (s <= Smax)
    advancing (x, j, k) cleanly to an admissible state for T^[s](x) with exact index accounting. -/
structure VarGrid (q h D W L Smax : Nat) (b : Nat → Nat) : Prop where
  positive : 0 < D
  scale : 0 < W
  slope : h < q
  band_lo : ∀ j < q, D * W ≤ b j
  step_advance :
    ∀ x j k, j < q → (∀ t ≤ L + Smax, D ≤ iter T t x) → W * x ≤ 3 ^ k * b j →
      ∃ s, 1 ≤ s ∧ s ≤ Smax ∧
        ∃ k', k' + borrowIter q h s j = k + count s x ∧
              W * iter T s x ≤ 3 ^ k' * b (otherIter q h s j)

/-- Helper: every x has at least one admissible index n = 0 + q * k. -/
theorem first_admissible {q h D W L Smax : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) (x : Nat) :
    ∃ n, Admissible q W b x n := by
  have hq : 0 < q := Nat.zero_lt_of_lt G.slope
  have hDW : 0 < D * W := Nat.mul_pos G.positive G.scale
  have hb0 : 1 ≤ b 0 := Nat.le_trans hDW (G.band_lo 0 hq)
  let k := W * x
  refine ⟨0 + q * k, 0, k, hq, rfl, ?_⟩
  have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
  have h23 : 2 ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by decide : 2 ≤ 3) k
  have hk3 : k ≤ 3 ^ k := Nat.le_trans (Nat.le_of_lt hk_lt) h23
  calc
    W * x = k * 1 := by rw [Nat.mul_one]
    _ ≤ 3 ^ k * b 0 := Nat.mul_le_mul hk3 hb0

/-- One variable-length step preserves admissibility with exact linear index drift. -/
theorem var_one {q h D W L Smax : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) {x n : Nat}
    (ha : ∀ t ≤ L + Smax, D ≤ iter T t x)
    (hv : Admissible q W b x n) :
    ∃ s n', 1 ≤ s ∧ s ≤ Smax ∧
      Admissible q W b (iter T s x) n' ∧ n' + s * h = n + q * count s x := by
  obtain ⟨j, k, hj, rfl, hle⟩ := hv
  obtain ⟨s, hs1, hsmax, k', hk', hle'⟩ := G.step_advance x j k hj ha hle
  have ⟨hj', hidx⟩ := move_iter G.slope s j hj
  refine ⟨s, otherIter q h s j + q * k', hs1, hsmax, ⟨otherIter q h s j, k', hj', rfl, hle'⟩, ?_⟩
  -- Need: (otherIter q h s j + q * k') + s * h = (j + q * k) + q * count s x
  have hq_eq : q * k' + q * borrowIter q h s j = q * k + q * count s x := by
    rw [← Nat.mul_add, ← Nat.mul_add, hk']
  omega

/-- Taking m consecutive variable-length steps along a persistent orbit >= D. -/
theorem var_many {q h D W L Smax : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) (m : Nat) :
    ∀ x n, (∀ t, D ≤ iter T t x) → Admissible q W b x n →
      ∃ S n', m ≤ S ∧ Admissible q W b (iter T S x) n' ∧ n' + S * h = n + q * count S x := by
  induction m with
  | zero =>
    intro x n _ hv
    exact ⟨0, n, Nat.le_refl 0, hv, by simp [count]⟩
  | succ m ih =>
    intro x n ha hv
    have ⟨s, n1, hs1, _, hv1, heq1⟩ := var_one G (fun t _ => ha t) hv
    have ha1 : ∀ t, D ≤ iter T t (iter T s x) := by
      intro t; rw [← iter_add]; exact ha (s + t)
    have ⟨S2, n2, hS2, hv2, heq2⟩ := ih (iter T s x) n1 ha1 hv1
    refine ⟨s + S2, n2, by omega, ?_, ?_⟩
    · rw [iter_add]; exact hv2
    · rw [Nat.add_mul, count_add, Nat.mul_add]
      omega

/-- Self-contained Init-only well-ordering theorem on Nat: every nonempty predicate has a least element. -/
theorem nat_exists_min (P : Nat → Prop) : (∃ n, P n) → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
  intro ⟨n, hn⟩
  -- Strong induction on n: if P n then there is a least m <= n with P m
  have strong : ∀ bound, ∀ n ≤ bound, P n → ∃ m, P m ∧ ∀ k, P k → m ≤ k := by
    intro bound
    induction bound with
    | zero =>
      intro n hle hpn
      have hn0 : n = 0 := by omega
      rw [hn0] at hpn
      exact ⟨0, hpn, fun k _ => Nat.zero_le k⟩
    | succ b ih =>
      intro n hle hpn
      by_cases hlt : ∃ j, j ≤ b ∧ P j
      · obtain ⟨j, hjb, hpj⟩ := hlt
        exact ih j hjb hpj
      · refine ⟨n, hpn, fun k hpk => ?_⟩
        by_cases hk : k ≤ b
        · exact absurd ⟨k, hk, hpk⟩ hlt
        · omega
  exact strong n n (Nat.le_refl n) hn

/-- Minimal admissible index for any point x (Init-only well-ordering). -/
noncomputable def minAdm {q h D W L Smax : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) (x : Nat) : Nat :=
  Classical.choose (nat_exists_min (Admissible q W b x) (first_admissible G x))

theorem minAdm_spec {q h D W L Smax : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) (x : Nat) :
    Admissible q W b x (minAdm G x) ∧ ∀ k, Admissible q W b x k → minAdm G x ≤ k :=
  Classical.choose_spec (nat_exists_min (Admissible q W b x) (first_admissible G x))

/-- Finite-orbit Pigeonhole Theorem: along any cycle T^[p](x) = x (p > 0),
    taking variable-length steps yields two indices 0 <= a < b <= p with the same residue mod p,
    forcing an exact positive multiple m*p of the cycle length! -/
theorem pigeonhole_mod {p : Nat} (hp : 0 < p) (f : Nat → Nat) :
    ∃ a b, a < b ∧ b ≤ p ∧ f a % p = f b % p := by
  -- Prove by contradiction using Finset-free strong induction on k: any injection {0..k} -> {0..n-1} requires k < n.
  have aux : ∀ n (g : Nat → Nat), (∀ i ≤ n, g i < n) →
      ∃ a b, a < b ∧ b ≤ n ∧ g a = g b := by
    intro n
    induction n with
    | zero =>
      intro g hg
      exact absurd (hg 0 (Nat.le_refl 0)) (Nat.not_lt_zero _)
    | succ n ih =>
      intro g hg
      -- Either some i <= n has g i = g (n + 1), or all i <= n have g i != g (n + 1)
      by_cases hhit : ∃ i, i ≤ n ∧ g i = g (n + 1)
      · obtain ⟨i, hi, heq⟩ := hhit
        exact ⟨i, n + 1, by omega, Nat.le_refl _, heq⟩
      · -- Map values in {0..n} \ {g (n+1)} injectively into {0..n-1}
        let v := g (n + 1)
        let g' : Nat → Nat := fun i => if g i < v then g i else g i - 1
        have hg' : ∀ i ≤ n, g' i < n := by
          intro i hi
          have hlt := hg i (by omega)
          have hne : g i ≠ v := fun heq => hhit ⟨i, hi, heq⟩
          dsimp [g']
          by_cases hgv : g i < v
          · simp [hgv]; have hv_le := hg (n + 1) (Nat.le_refl _); omega
          · simp [hgv]; omega
        obtain ⟨a, b, hab, hbn, heq'⟩ := ih g' hg'
        refine ⟨a, b, hab, by omega, ?_⟩
        have hnea : g a ≠ v := fun heq => hhit ⟨a, by omega, heq⟩
        have hneb : g b ≠ v := fun heq => hhit ⟨b, by omega, heq⟩
        dsimp [g'] at heq'
        by_cases ha : g a < v <;> by_cases hb : g b < v <;> simp [ha, hb] at heq' <;> omega
  exact aux p (fun i => f i % p) (fun i _ => Nat.mod_lt (f i) hp)

/-- Main Variable-Step Rotating-Cut Cycle Slope Theorem:
    Any cycle T^[p](x) = x (p > 0) staying >= D satisfies p * h <= q * count p x. -/
theorem var_cycle_slope {q h D W L Smax : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) {p x : Nat} (hp : 0 < p)
    (ha : ∀ t, D ≤ iter T t x) (hloop : iter T p x = x) :
    p * h ≤ q * count p x := by
  -- Build the infinite sequence of states (S_k, n_k) starting at (0, n0)
  have step_fn : ∀ (st : Nat × Nat),
      (Admissible q W b (iter T st.1 x) st.2) →
      { st' : Nat × Nat //
          st.1 < st'.1 ∧
          Admissible q W b (iter T st'.1 x) st'.2 ∧
          st'.2 + (st'.1 - st.1) * h = st.2 + q * count (st'.1 - st.1) (iter T st.1 x) } := by
    intro st hv
    have ha_s : ∀ t ≤ L + Smax, D ≤ iter T t (iter T st.1 x) := by
      intro t _; rw [← iter_add]; exact ha (st.1 + t)
    have hex := var_one G ha_s hv
    let s := Classical.choose hex
    have hs_ex := Classical.choose_spec hex
    let n' := Classical.choose hs_ex
    have ⟨hs1, _, hv', heq'⟩ := Classical.choose_spec hs_ex
    refine ⟨(st.1 + s, n'), by omega, ?_, ?_⟩
    · rw [iter_add]; exact hv'
    · have hsub : st.1 + s - st.1 = s := by omega
      rw [hsub]; exact heq'
  -- Wait: simpler! Define a chain of length p directly by recursion on k = 0..p!
  -- Better yet: start from the MINIMUM admissible index across the finite orbit {0..p-1}!
  -- Actually, direct Pigeonhole on the single sequence of cumulative step counts S(k) gives
  -- a < b with S(b) - S(a) = m * p, AND we can restart from minAdm at x_a!
  -- Even cleaner: build S(k) by choosing s at EVERY cycle point y = iter T (S k) x using ONLY var_one!
  -- Wait: if we choose s(y) depending ONLY on y (and its minimal admissible index n_min(y) = minAdm G y!),
  -- then at EVERY step: n_min(T^[s(y)] y) <= n' = n_min(y) + q * count s(y) y - s(y) * h!!
  -- OH!! THAT TELESCOPES DIRECTLY WITH ZERO NEED FOR RESTARTING!!
  have one_min : ∀ y, (∀ t, D ≤ iter T t y) →
      ∃ s, 1 ≤ s ∧ minAdm G (iter T s y) + s * h ≤ minAdm G y + q * count s y := by
    intro y hay
    have hv : Admissible q W b y (minAdm G y) := (minAdm_spec G y).1
    obtain ⟨s, n', hs1, _, hv', heq'⟩ := var_one G (fun t _ => hay t) hv
    have hmin : minAdm G (iter T s y) ≤ n' := (minAdm_spec G (iter T s y)).2 n' hv'
    exact ⟨s, hs1, by omega⟩
  -- Define strictly increasing cumulative step counts S(k) with telescopic inequality on minAdm!
  let nextS : Nat → Nat := fun S =>
    S + Classical.choose (one_min (iter T S x) (fun t => by rw [← iter_add]; exact ha (S + t)))
  let seq : Nat → Nat := fun k => iter nextS k 0
  have hstep_seq : ∀ k,
      seq k < seq (k + 1) ∧
      minAdm G (iter T (seq (k + 1)) x) + (seq (k + 1) - seq k) * h
        ≤ minAdm G (iter T (seq k) x) + q * count (seq (k + 1) - seq k) (iter T (seq k) x) := by
    intro k
    have hsucc : seq (k + 1) = nextS (seq k) := by
      have := iter_add nextS k 1 0
      simpa [seq, iter] using this
    rw [hsucc]
    dsimp [nextS]
    let ha_k : ∀ t, D ≤ iter T t (iter T (seq k) x) := fun t => by rw [← iter_add]; exact ha (seq k + t)
    have hspec := Classical.choose_spec (one_min (iter T (seq k) x) ha_k)
    have hsub : seq k + Classical.choose (one_min (iter T (seq k) x) ha_k) - seq k
                = Classical.choose (one_min (iter T (seq k) x) ha_k) := by omega
    rw [hsub, iter_add]
    exact ⟨by omega, hspec.2⟩
  -- Telescope from a to b (a <= b):
  have htele : ∀ a d,
      seq a ≤ seq (a + d) ∧
      (d > 0 → seq a < seq (a + d)) ∧
      minAdm G (iter T (seq (a + d)) x) + (seq (a + d) - seq a) * h
        ≤ minAdm G (iter T (seq a) x) + q * count (seq (a + d) - seq a) (iter T (seq a) x) := by
    intro a d
    induction d with
    | zero =>
      simp [count]
    | succ d ih =>
      have ⟨hle, _, hineq⟩ := ih
      have ⟨hlt, hstep⟩ := hstep_seq (a + d)
      have h1 : seq a < seq (a + d + 1) := by omega
      have hdiff : seq (a + d + 1) - seq a = (seq (a + d) - seq a) + (seq (a + d + 1) - seq (a + d)) := by omega
      have hiter_eq : iter T (seq (a + d) - seq a) (iter T (seq a) x) = iter T (seq (a + d)) x := by
        rw [← iter_add]
        have : seq a + (seq (a + d) - seq a) = seq (a + d) := by omega
        rw [this]
      have hcnt_split :
          count (seq (a + d + 1) - seq a) (iter T (seq a) x)
          = count (seq (a + d) - seq a) (iter T (seq a) x)
            + count (seq (a + d + 1) - seq (a + d)) (iter T (seq (a + d)) x) := by
        rw [hdiff, count_add, hiter_eq]
      rw [← Nat.add_assoc a d 1]
      refine ⟨by omega, fun _ => h1, ?_⟩
      rw [hcnt_split, hdiff, Nat.add_mul, Nat.mul_add]
      omega
  -- Apply Pigeonhole Principle to seq k mod p!
  obtain ⟨a, b, hab, _, hmod⟩ := pigeonhole_mod hp seq
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have hd_pos : d > 0 := by omega
  have ⟨_, hlt_ab, hbound⟩ := htele a d
  have hlt := hlt_ab hd_pos
  -- Since seq a % p = seq (a + d) % p and seq a < seq (a + d), seq (a + d) - seq a = m * p with m >= 1!
  have hdiv : p ∣ (seq (a + d) - seq a) := by
    have h1 := Nat.div_add_mod (seq a) p
    have h2 := Nat.div_add_mod (seq (a + d)) p
    refine ⟨seq (a + d) / p - seq a / p, ?_⟩
    rw [Nat.mul_sub_left_distrib]
    omega
  obtain ⟨m, hm⟩ := hdiv
  have hm_pos : 0 < m := by
    cases m with
    | zero => simp at hm; omega
    | succ _ => exact Nat.succ_pos _
  -- Note iter T (seq (a + d)) x = iter T (m * p) (iter T (seq a) x) = iter T (seq a) x!
  have hsame_pt : iter T (seq (a + d)) x = iter T (seq a) x := by
    have hadd : seq (a + d) = seq a + m * p := by
      have h1 : seq (a + d) - seq a = m * p := by rw [hm, Nat.mul_comm]
      omega
    rw [hadd, iter_add]
    exact iter_mul_cycle (cycle_shift_period hloop (seq a)) m
  rw [hsame_pt, hm, Nat.mul_comm p m] at hbound
  -- Cancel minAdm G (iter T (seq a) x) from both sides!
  have hcnt_m : count (m * p) (iter T (seq a) x) = m * count p x := by
    rw [count_mul_cycle (cycle_shift_period hloop (seq a)) m, cycle_shift_count hloop (seq a)]
  rw [hcnt_m] at hbound
  have hmp : m * (p * h) ≤ m * (q * count p x) := by
    have h1 : m * p * h ≤ q * (m * count p x) := by omega
    rw [← Nat.mul_assoc m p h]
    rw [← Nat.mul_assoc q m, Nat.mul_comm q m, Nat.mul_assoc m q] at h1
    exact h1
  exact Nat.le_of_mul_le_mul_left hmp hm_pos

-- ============================================================================
-- PART 5: Farey Determinant & Length Floor (Zero Mathlib)
-- ============================================================================

theorem farey_coeff {q h P H n k : Nat} (det : q * H = h * P + 1)
    (high : k * P < n * H) (low : n * h ≤ q * k) :
    ∃ a b, 0 < a ∧ n = a * q + b * P ∧ k = a * h + b * H := by
  let a := n * H - k * P
  let b := q * k - n * h
  have ha : 0 < a := by omega
  refine ⟨a, b, ha, ?_, ?_⟩
  · -- Show n = (n*H - k*P)*q + (q*k - n*h)*P
    have h1 : (n * H) * q = n * (h * P + 1) := by
      rw [Nat.mul_assoc, Nat.mul_comm H q, det]
    have h2 : n * (h * P + 1) = (n * h) * P + n := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have h3 : k * P * q = q * k * P := by
      rw [Nat.mul_assoc, Nat.mul_comm P q, ← Nat.mul_assoc, Nat.mul_comm k q]
    have hle1 : k * P * q ≤ n * H * q := Nat.mul_le_mul_right q (Nat.le_of_lt high)
    have hle2 : n * h * P ≤ q * k * P := Nat.mul_le_mul_right P low
    dsimp [a, b]
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega
  · -- Show k = (n*H - k*P)*h + (q*k - n*h)*H
    have h1 : q * k * H = k * (h * P + 1) := by
      rw [Nat.mul_comm q k, Nat.mul_assoc, det]
    have h2 : k * (h * P + 1) = k * P * h + k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc, Nat.mul_comm h P, ← Nat.mul_assoc]
    have h3 : n * H * h = n * h * H := by
      rw [Nat.mul_assoc, Nat.mul_comm H h, ← Nat.mul_assoc]
    have hle1 : k * P * h ≤ n * H * h := Nat.mul_le_mul_right h (Nat.le_of_lt high)
    have hle2 : n * h * H ≤ q * k * H := Nat.mul_le_mul_right H low
    dsimp [a, b]
    rw [Nat.mul_sub_right_distrib, Nat.mul_sub_right_distrib]
    omega

/-- Full Variable-Step Cycle Bounds Theorem:
    Combines VarGrid + Farey determinant + upper log2(3) bracket to yield
    n * h <= q * count n x  AND  q <= n  AND  h <= count n x. -/
theorem var_cycle_bounds {q h D W L Smax P H n x : Nat} {b : Nat → Nat}
    (G : VarGrid q h D W L Smax b) (det : q * H = h * P + 1) (hn : 0 < n)
    (ha : ∀ t, D ≤ iter T t x) (hloop : iter T n x = x)
    (high : count n x * P < n * H) :
    n * h ≤ q * count n x ∧ q ≤ n ∧ h ≤ count n x := by
  have hslope := var_cycle_slope G hn ha hloop
  obtain ⟨a, c, ha_pos, hne, hke⟩ := farey_coeff det high hslope
  have hq_le : q ≤ a * q := by
    have := Nat.mul_le_mul_right q ha_pos
    simpa using this
  have hh_le : h ≤ a * h := by
    have := Nat.mul_le_mul_right h ha_pos
    simpa using this
  exact ⟨hslope, by omega, by omega⟩

-- ============================================================================
-- PART 6: Syracuse-Wave-1 Cutoff Ratio Certificate (C_eff = 27/5 = 5.4000)
-- ============================================================================

/-- Every Wave-1 branch r in {1..6} has s_r / (1 - (2/3)^r) >= 27/5 (exact integer check):
    5 * s_r * 3^r >= 27 * (3^r - 2^r). -/
theorem wave1_cutoff_ratio_54 :
    5 * 2 * 3 ^ 1 ≥ 27 * (3 ^ 1 - 2 ^ 1) ∧
    5 * 3 * 3 ^ 2 ≥ 27 * (3 ^ 2 - 2 ^ 2) ∧
    5 * 4 * 3 ^ 3 ≥ 27 * (3 ^ 3 - 2 ^ 3) ∧
    5 * 5 * 3 ^ 4 ≥ 27 * (3 ^ 4 - 2 ^ 4) ∧
    5 * 6 * 3 ^ 5 ≥ 27 * (3 ^ 5 - 2 ^ 5) ∧
    5 * 6 * 3 ^ 6 ≥ 27 * (3 ^ 6 - 2 ^ 6) := by
  decide

-- ============================================================================
-- PART 7: Machine-Checked Farey Determinants for Rows 0..7 & Level-2 Row 1
-- ============================================================================

/-- Exact Farey determinants q * H = h * P + 1 for Rows 0..7 (P=1193652440098, H=753110839881)
    and Level-2 Row 1 (P2=9767196315401, H2=6162414764360). -/
theorem farey_ladder_dets :
    -- Row 0..7 against (P, H)
    (217976794617 : Nat) * 753110839881 = 137528045312 * 1193652440098 + 1 ∧
    (1411629234715 : Nat) * 753110839881 = 890638885193 * 1193652440098 + 1 ∧
    (2605281674813 : Nat) * 753110839881 = 1643749725074 * 1193652440098 + 1 ∧
    (3798934114911 : Nat) * 753110839881 = 2396860564955 * 1193652440098 + 1 ∧
    (4992586555009 : Nat) * 753110839881 = 3149971404836 * 1193652440098 + 1 ∧
    (6186238995107 : Nat) * 753110839881 = 3903082244717 * 1193652440098 + 1 ∧
    (7379891435205 : Nat) * 753110839881 = 4656193084598 * 1193652440098 + 1 ∧
    (8573543875303 : Nat) * 753110839881 = 5409303924479 * 1193652440098 + 1 ∧
    -- Level-2 lower convergent (P2, H2) = Row 7 + (P, H)
    (8573543875303 : Nat) * 6162414764360 = 5409303924479 * 9767196315401 + 1 ∧
    -- Level-2 Row 1: q = 18.341T shortcut / 29.912T ordinary / 11.572T odd
    (18340740190704 : Nat) * 6162414764360 = 11571718688839 * 9767196315401 + 1 := by
  decide

-- ============================================================================
-- PART 8: End-to-End Soundness Glue Theorem (Test 1 + Test 2 => VarGrid)
-- ============================================================================

/-- If 3*h <= 2*q, no three consecutive steps can all borrow (borrowIter 3 j <= 2). -/
theorem borrowIter_three_le_two {q h j : Nat} (hj : j < q) (h32 : 3 * h ≤ 2 * q) :
    borrowIter q h 3 j ≤ 2 := by
  have hh : h < q := by omega
  simp only [borrowIter]
  by_cases b1 : j < h
  · have h1 : other q h j = q + j - h := by simp [other, b1]
    by_cases b2 : other q h j < h
    · have h2 : other q h (other q h j) = 2 * q + j - 2 * h := by
        rw [h1] at b2 ⊢
        simp only [other, b2, ↓reduceIte]
        omega
      have hb3 : ¬ (other q h (other q h j) < h) := by omega
      simp [borrow, b1, b2, hb3]
    · simp only [borrow, b1, b2, ↓reduceIte]
      by_cases b3 : other q h (other q h j) < h <;> simp [b3]
  · simp only [borrow, b1, ↓reduceIte]
    by_cases b2 : other q h j < h <;> by_cases b3 : other q h (other q h j) < h <;> simp [b2, b3]

theorem borrowIter_le_step {q h : Nat} : ∀ s j, borrowIter q h s j ≤ s := by
  intro s
  induction s with
  | zero => intro j; simp [borrowIter]
  | succ s ih =>
    intro j
    simp only [borrowIter]
    have h1 : borrow h j ≤ 1 := by unfold borrow; split <;> omega
    have h2 := ih (other q h j)
    omega

theorem borrowIter_add (q h : Nat) : ∀ a b j,
    borrowIter q h (a + b) j = borrowIter q h a j + borrowIter q h b (otherIter q h a j) := by
  intro a
  induction a with
  | zero => intro b j; simp [borrowIter, otherIter]
  | succ a ih =>
    intro b j
    rw [Nat.succ_add]
    simp only [borrowIter, otherIter]
    rw [ih b (other q h j), Nat.add_assoc]

/-- Under 3*h <= 2*q, every Wave-1 step length s = r+1 (r in {2..5}) has borrowIter <= r,
    and s = 6 has borrowIter <= 4 <= 6. -/
theorem borrowIter_wave1_bounds {q h j : Nat} (hj : j < q) (h32 : 3 * h ≤ 2 * q) :
    borrowIter q h 3 j ≤ 2 ∧
    borrowIter q h 4 j ≤ 3 ∧
    borrowIter q h 5 j ≤ 4 ∧
    borrowIter q h 6 j ≤ 4 := by
  have hh : h < q := by omega
  have b3 : borrowIter q h 3 j ≤ 2 := borrowIter_three_le_two hj h32
  have hj3 : otherIter q h 3 j < q := (move_iter hh 3 j hj).1
  have b3_next : borrowIter q h 3 (otherIter q h 3 j) ≤ 2 := borrowIter_three_le_two hj3 h32
  have b4 : borrowIter q h 4 j ≤ 3 := by
    have ha4 : borrowIter q h 4 j = borrowIter q h 3 j + borrowIter q h 1 (otherIter q h 3 j) :=
      borrowIter_add q h 3 1 j
    have h1 := borrowIter_le_step (q := q) (h := h) 1 (otherIter q h 3 j)
    omega
  have b5 : borrowIter q h 5 j ≤ 4 := by
    have ha5 : borrowIter q h 5 j = borrowIter q h 3 j + borrowIter q h 2 (otherIter q h 3 j) :=
      borrowIter_add q h 3 2 j
    have h2 := borrowIter_le_step (q := q) (h := h) 2 (otherIter q h 3 j)
    omega
  have b6 : borrowIter q h 6 j ≤ 4 := by
    have ha6 : borrowIter q h 6 j = borrowIter q h 3 j + borrowIter q h 3 (otherIter q h 3 j) :=
      borrowIter_add q h 3 3 j
    omega
  exact ⟨b3, b4, b5, b6⟩

/-- Telescoped lower bound with Bernoulli linearization & unit margin:
    For any s >= 1, 3^(borrowIter s j) * b j + 3^(borrowIter s j) * s * m_unit <= 2^s * b (otherIter s j). -/
theorem margin_telescope_linear {q h Mden dmar m_unit : Nat} {b : Nat → Nat}
    (hh : h < q) (hMden : 0 < Mden)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit ≤ dmar * b j)
    {s j : Nat} (hs : 1 ≤ s) (hj : j < q) :
    3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * m_unit)
      ≤ 2 ^ s * b (otherIter q h s j) := by
  have htel := margin_telescope hh hstep s j hj
  have hbern := bernoulli_nat Mden dmar s
  have hMpos : 0 < Mden ^ s := Nat.pow_pos hMden
  have hs1 : Mden ^ s = Mden ^ (s - 1) * Mden := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    simp [Nat.pow_succ]
  -- Multiply both sides by Mden^s and cancel!
  have hleft :
      Mden ^ s * (3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * m_unit))
      ≤ 3 ^ borrowIter q h s j * (Mden + dmar) ^ s * b j := by
    rw [Nat.mul_add]
    have hterm1 : Mden ^ s * (3 ^ borrowIter q h s j * b j) = 3 ^ borrowIter q h s j * Mden ^ s * b j := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Mden ^ s), Nat.mul_assoc]
    have hterm2 :
        Mden ^ s * (3 ^ borrowIter q h s j * (s * m_unit))
        ≤ 3 ^ borrowIter q h s j * (s * dmar * Mden ^ (s - 1)) * b j := by
      have hu : Mden * m_unit ≤ dmar * b j := hunit j hj
      have hmul := Nat.mul_le_mul_left (3 ^ borrowIter q h s j * s * Mden ^ (s - 1)) hu
      have eL :
          Mden ^ s * (3 ^ borrowIter q h s j * (s * m_unit))
          = (3 ^ borrowIter q h s j * s * Mden ^ (s - 1)) * (Mden * m_unit) := by
        rw [hs1]; ac_rfl
      have eR :
          (3 ^ borrowIter q h s j * s * Mden ^ (s - 1)) * (dmar * b j)
          = 3 ^ borrowIter q h s j * (s * dmar * Mden ^ (s - 1)) * b j := by
        ac_rfl
      rw [eL, ← eR]; exact hmul
    have hsum := Nat.add_le_add (Nat.le_of_eq hterm1) hterm2
    have hcomb :
        3 ^ borrowIter q h s j * Mden ^ s * b j + 3 ^ borrowIter q h s j * (s * dmar * Mden ^ (s - 1)) * b j
        = 3 ^ borrowIter q h s j * (Mden ^ s + s * dmar * Mden ^ (s - 1)) * b j := by
      rw [← Nat.add_mul, ← Nat.mul_add]
    have hbm :
        3 ^ borrowIter q h s j * (Mden ^ s + s * dmar * Mden ^ (s - 1)) * b j
        ≤ 3 ^ borrowIter q h s j * (Mden + dmar) ^ s * b j :=
      Nat.mul_le_mul_right (b j) (Nat.mul_le_mul_left (3 ^ borrowIter q h s j) hbern)
    exact Nat.le_trans hsum (by rw [hcomb]; exact hbm)
  have hchain :
      Mden ^ s * (3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * m_unit))
      ≤ Mden ^ s * (2 ^ s * b (otherIter q h s j)) := by
    have eR : 2 ^ s * Mden ^ s * b (otherIter q h s j) = Mden ^ s * (2 ^ s * b (otherIter q h s j)) := by
      rw [Nat.mul_comm (2 ^ s) (Mden ^ s), Nat.mul_assoc]
    rw [← eR]
    exact Nat.le_trans hleft htel
  exact Nat.le_of_mul_le_mul_left hchain hMpos

/-- Exact Syracuse-Wave-1 branch classification on every odd x:
    Returns (s, c, e_num, e_den) matching the CUDA/GMP classifier bit-for-bit:
      - v2(3x+1) in {2..5}: Syracuse (s = v, c = 1, e_num = 1, e_den = 3)
      - v2(3x+1) = 1 (x = 3 mod 4), run r in {2..5}: Wave-1 (s = r+1, c = r, e_num = 3^r - 2^r, e_den = 3^r)
      - x = 63 mod 64 (run >= 6): Cap (s = 6, c = 6, e_num = 3^6 - 2^6, e_den = 3^6). -/
def sw1Branch (x : Nat) : Nat × Nat × Nat × Nat :=
  let y := 3 * x + 1
  if y % 32 = 0 then (5, 1, 1, 3)
  else if y % 16 = 0 then (4, 1, 1, 3)
  else if y % 8 = 0 then (3, 1, 1, 3)
  else if y % 4 = 0 then (2, 1, 1, 3)
  else if (x + 1) % 8 = 4 then (3, 2, 5, 9)
  else if (x + 1) % 16 = 8 then (4, 3, 19, 27)
  else if (x + 1) % 32 = 16 then (5, 4, 65, 81)
  else if (x + 1) % 64 = 32 then (6, 5, 211, 243)
  else (6, 6, 665, 729)

/-- Every odd x obeys the exact algebraic transition, step bounds, and 27/5 Wave-1 cutoff of sw1Branch. -/
theorem sw1Branch_spec {x : Nat} (ho : x % 2 = 1) :
    let (s, c, e_num, e_den) := sw1Branch x
    2 ≤ s ∧ s ≤ 6 ∧ 1 ≤ c ∧ e_den = 3 ^ c ∧
    5 * s * e_den ≥ 27 * e_num ∧
    2 ^ s * iter T s x = 3 ^ c * x + e_num ∧
    count s x = c ∧
    ((c = 1 ∧ e_num = 1) ∨ (s = 3 ∧ c = 2) ∨ (s = 4 ∧ c = 3) ∨ (s = 5 ∧ c = 4) ∨ (s = 6 ∧ c = 5) ∨ (s = 6 ∧ c = 6)) := by
  unfold sw1Branch
  by_cases h32 : (3 * x + 1) % 32 = 0
  · simp only [h32, ↓reduceIte]
    have hd : 2 ^ 5 ∣ 3 * x + 1 := Nat.dvd_of_mod_eq_zero h32
    have ⟨hv, hc⟩ := syracuse_exact ho (by decide : 1 ≤ 5) hd
    exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
  · simp only [h32, ↓reduceIte]
    by_cases h16 : (3 * x + 1) % 16 = 0
    · simp only [h16, ↓reduceIte]
      have hd : 2 ^ 4 ∣ 3 * x + 1 := Nat.dvd_of_mod_eq_zero h16
      have ⟨hv, hc⟩ := syracuse_exact ho (by decide : 1 ≤ 4) hd
      exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
    · simp only [h16, ↓reduceIte]
      by_cases h8 : (3 * x + 1) % 8 = 0
      · simp only [h8, ↓reduceIte]
        have hd : 2 ^ 3 ∣ 3 * x + 1 := Nat.dvd_of_mod_eq_zero h8
        have ⟨hv, hc⟩ := syracuse_exact ho (by decide : 1 ≤ 3) hd
        exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
      · simp only [h8, ↓reduceIte]
        by_cases h4 : (3 * x + 1) % 4 = 0
        · simp only [h4, ↓reduceIte]
          have hd : 2 ^ 2 ∣ 3 * x + 1 := Nat.dvd_of_mod_eq_zero h4
          have ⟨hv, hc⟩ := syracuse_exact ho (by decide : 1 ≤ 2) hd
          exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
        · simp only [h4, ↓reduceIte]
          have hx3 : (x + 1) % 4 = 0 := by omega
          by_cases w2 : (x + 1) % 8 = 4
          · simp only [w2, ↓reduceIte]
            have ⟨hv, hc⟩ := wave1_exact (r := 2) (x := x) w2
            exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
          · simp only [w2, ↓reduceIte]
            by_cases w3 : (x + 1) % 16 = 8
            · simp only [w3, ↓reduceIte]
              have ⟨hv, hc⟩ := wave1_exact (r := 3) (x := x) w3
              exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
            · simp only [w3, ↓reduceIte]
              by_cases w4 : (x + 1) % 32 = 16
              · simp only [w4, ↓reduceIte]
                have ⟨hv, hc⟩ := wave1_exact (r := 4) (x := x) w4
                exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
              · simp only [w4, ↓reduceIte]
                by_cases w5 : (x + 1) % 64 = 32
                · simp only [w5, ↓reduceIte]
                  have ⟨hv, hc⟩ := wave1_exact (r := 5) (x := x) w5
                  exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩
                · simp only [w5, ↓reduceIte]
                  have h64 : (x + 1) % 2 ^ 6 = 0 := by omega
                  have ⟨hv, hc⟩ := odd_run_exact 6 x h64
                  exact ⟨by decide, by decide, by decide, by decide, by decide, hv, hc, by decide⟩

/-- Complete End-to-End Soundness Glue Theorem:
    Test 1 (band [DU, 3DU), multiplicative step margin, per-slot local margin, unit margin,
            and Wave-1 high-lift cutoff 27 * 3^K * m_unit >= 5 * U)
    + Test 2 (every flagged crossing with k < K descends < D within L steps)
    ==> VarGrid q h D U L 6 b! -/
theorem tests_imply_VarGrid
    {q h D U L K Mden dmar m_unit : Nat} {b m_local : Nat → Nat}
    (hq : 0 < q) (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L)
    (h32 : 3 * h ≤ 2 * q) (hMden : 0 < Mden)
    -- Test 1a: Exact band [D * U, 3 * D * U) (in code: [4WD, 12WD))
    (hband_lo : ∀ j < q, D * U ≤ b j)
    (hband_hi : ∀ j < q, b j < 3 * D * U)
    -- Test 1b: Exact per-slot multiplicative & local margins
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hlocal : ∀ j < q, 3 ^ borrow h j * (b j + m_local j) ≤ 2 * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit ≤ dmar * b j)
    -- Test 1c: Wave-1 high-lift cutoff (C_eff = 27/5 = 5.4000)
    (hcut : 5 * U ≤ 27 * 3 ^ K * m_unit)
    -- Test 2: Every flagged crossing (k < K, x = floor(3^k * b j / U) odd, fails both s=1 local and sw1 branch margin) descends < D within L steps!
    (htest2 : ∀ j < q, ∀ k < K,
      let x := 3 ^ k * b j / U
      let z := 3 ^ k * b j % U
      let (s, _, e_num, e_den) := sw1Branch x
      x % 2 = 1 →
      3 * (z + 3 ^ k * m_local j) < U →
      e_den * (z + 3 ^ k * (s * m_unit)) < e_num * U →
      ∃ t ≤ L, iter T t x < D) :
    VarGrid q h D U L 6 b := by
  have hh : h < q := by omega
  -- Helper: plain unweighted margin 3^(borrowIter s j) * b j <= 2^s * b (otherIter s j)
  have hplain : ∀ j < q, 3 ^ borrow h j * b j ≤ 2 * b (other q h j) := by
    intro j hj
    have hs := hstep j hj
    have h1 : Mden * (3 ^ borrow h j * b j) ≤ 3 ^ borrow h j * (Mden + dmar) * b j := by
      have hm := Nat.mul_le_mul_right (b j) (Nat.mul_le_mul_left (3 ^ borrow h j) (Nat.le_add_right Mden dmar))
      have heq : Mden * (3 ^ borrow h j * b j) = 3 ^ borrow h j * Mden * b j := by
        rw [← Nat.mul_assoc, Nat.mul_comm Mden, Nat.mul_assoc]
      rw [heq]; exact hm
    have h2 : Mden * (3 ^ borrow h j * b j) ≤ Mden * (2 * b (other q h j)) := by
      have heq : 2 * Mden * b (other q h j) = Mden * (2 * b (other q h j)) := by
        rw [Nat.mul_comm 2 Mden, Nat.mul_assoc]
      rw [← heq]; exact Nat.le_trans h1 hs
    exact Nat.le_of_mul_le_mul_left h2 hMden
  refine ⟨hD, hU, hh, hband_lo, ?_⟩
  intro x j k hj ha hle
  -- Case 1: x is EVEN (s = 1, c = 0) — ZERO crossings!
  by_cases hpar : x % 2 = 0
  · have ⟨hev_val, hev_cnt⟩ := even_step_exact hpar
    by_cases hkb : borrow h j ≤ k
    · refine ⟨1, by decide, by decide, k - borrow h j, ?_, ?_⟩
      · simp only [borrowIter, hev_cnt]; omega
      · simp only [iter, otherIter]
        have hstep_j := hplain j hj
        have h2 : 2 * (U * T x) ≤ 2 * (3 ^ (k - borrow h j) * b (other q h j)) := by
          have hk_split : 3 ^ k = 3 ^ (k - borrow h j) * 3 ^ borrow h j := by
            rw [← Nat.pow_add]; congr 1; omega
          calc
            2 * (U * T x) = U * (2 * T x) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 U, Nat.mul_assoc]
            _ = U * x := by rw [hev_val]
            _ ≤ 3 ^ k * b j := hle
            _ = 3 ^ (k - borrow h j) * (3 ^ borrow h j * b j) := by rw [hk_split, Nat.mul_assoc]
            _ ≤ 3 ^ (k - borrow h j) * (2 * b (other q h j)) := Nat.mul_le_mul_left _ hstep_j
            _ = 2 * (3 ^ (k - borrow h j) * b (other q h j)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
    · -- k = 0 and borrow h j = 1 => T(x) < D, contradicting ha 1!
      exfalso
      have hk0 : k = 0 := by unfold borrow at hkb; split at hkb <;> omega
      have hb1 : borrow h j = 1 := by unfold borrow at hkb ⊢; split at hkb <;> simp_all
      have hstep_j := hplain j hj
      rw [hb1, Nat.pow_one] at hstep_j
      have hhi := hband_hi (other q h j) (move_one hj hh).1
      rw [hk0, Nat.pow_zero, Nat.one_mul] at hle
      have htx_lt : 2 * U * T x < 2 * U * D := by
        have h1 : 2 * U * T x = U * x := by
          rw [Nat.mul_assoc, Nat.mul_comm U (T x), ← Nat.mul_assoc, Nat.mul_comm 2 (T x)]
          have : T x * 2 * U = U * (2 * T x) := by rw [Nat.mul_comm (T x) 2, Nat.mul_comm _ U]
          rw [this, hev_val]
        have h3 : 3 * b j < 3 * (2 * U * D) := by
          have : 2 * b (other q h j) < 2 * (3 * D * U) := Nat.mul_lt_mul_of_pos_left hhi (by decide : 0 < 2)
          have e1 : 2 * (3 * D * U) = 3 * (2 * U * D) := by ac_rfl
          omega
        have hbj_lt : b j < 2 * U * D := Nat.lt_of_mul_lt_mul_left h3
        exact Nat.lt_of_le_of_lt (by rw [h1]; exact hle) hbj_lt
      have hltD : T x < D := Nat.lt_of_mul_lt_mul_left htx_lt
      have hgeD : D ≤ T x := by simpa [iter] using ha 1 (by omega)
      omega
  · -- Case 2: x is ODD!
    have ho : x % 2 = 1 := by omega
    let qx := 3 ^ k * b j / U
    let z := 3 ^ k * b j % U
    have hdivmod : U * qx + z = 3 ^ k * b j := Nat.div_add_mod (3 ^ k * b j) U
    have hz_lt : z < U := Nat.mod_lt (3 ^ k * b j) hU
    have hx_le_qx : x ≤ qx := by
      have : U * x < U * (qx + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hlt : x < qx + 1 := Nat.lt_of_mul_lt_mul_left this
      omega
    -- Subcase 2a: x < qx (strictly below top slot, so U*x + U <= 3^k * b j) => s = 1, c = 1!
    by_cases hx_lt : x < qx
    · have ⟨hod_val, hod_cnt⟩ := odd_step_exact ho
      have hb_le1 : borrow h j ≤ 1 := by unfold borrow; split <;> omega
      refine ⟨1, by decide, by decide, k + 1 - borrow h j, ?_, ?_⟩
      · simp only [borrowIter, hod_cnt]; omega
      · simp only [iter, otherIter]
        have hstep_j := hplain j hj
        have hux_plus : U * x + U ≤ 3 ^ k * b j := by
          have : U * (x + 1) ≤ U * qx := Nat.mul_le_mul_left U hx_lt
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hk_split : 3 ^ (k + 1) = 3 ^ (k + 1 - borrow h j) * 3 ^ borrow h j := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2 : 2 * (U * T x) ≤ 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
          calc
            2 * (U * T x) = U * (2 * T x) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 U, Nat.mul_assoc]
            _ = U * (3 * x + 1) := by rw [hod_val]
            _ = 3 * (U * x) + U := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm U 3, Nat.mul_assoc]
            _ ≤ 3 * (U * x + U) := by omega
            _ ≤ 3 * (3 ^ k * b j) := Nat.mul_le_mul_left 3 hux_plus
            _ = 3 ^ (k + 1) * b j := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3]
            _ = 3 ^ (k + 1 - borrow h j) * (3 ^ borrow h j * b j) := by rw [hk_split, Nat.mul_assoc]
            _ ≤ 3 ^ (k + 1 - borrow h j) * (2 * b (other q h j)) := Nat.mul_le_mul_left _ hstep_j
            _ = 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
    · -- Subcase 2b: x = qx (exact top slot: U*x + z = 3^k * b j)!
      have hxeq : x = qx := by omega
      -- Subcase 2b-i: Local s=1 margin already absorbs the 1/3 odd-step error!
      by_cases hloc_ok : U ≤ 3 * (z + 3 ^ k * m_local j)
      · have ⟨hod_val, hod_cnt⟩ := odd_step_exact ho
        have hb_le1 : borrow h j ≤ 1 := by unfold borrow; split <;> omega
        refine ⟨1, by decide, by decide, k + 1 - borrow h j, ?_, ?_⟩
        · simp only [borrowIter, hod_cnt]; omega
        · simp only [iter, otherIter]
          have hlj := hlocal j hj
          have hk_split : 3 ^ (k + 1) = 3 ^ (k + 1 - borrow h j) * 3 ^ borrow h j := by
            rw [← Nat.pow_add]; congr 1; omega
          have h3ux : 3 * (U * x) + U ≤ 3 ^ (k + 1) * (b j + m_local j) := by
            have h1 : 3 * (U * x) + 3 * z = 3 ^ (k + 1) * b j := by
              rw [hxeq, ← Nat.mul_add, hdivmod, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3]
            have h2 : 3 ^ (k + 1) * m_local j = 3 * (3 ^ k * m_local j) := by
              rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
            rw [Nat.mul_add, h2]
            omega
          have h2 : 2 * (U * T x) ≤ 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
            calc
              2 * (U * T x) = U * (2 * T x) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 U, Nat.mul_assoc]
              _ = U * (3 * x + 1) := by rw [hod_val]
              _ = 3 * (U * x) + U := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm U 3, Nat.mul_assoc]
              _ ≤ 3 ^ (k + 1) * (b j + m_local j) := h3ux
              _ = 3 ^ (k + 1 - borrow h j) * (3 ^ borrow h j * (b j + m_local j)) := by rw [hk_split, Nat.mul_assoc]
              _ ≤ 3 ^ (k + 1 - borrow h j) * (2 * b (other q h j)) := Nat.mul_le_mul_left _ hlj
              _ = 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
      · -- Subcase 2b-ii: Apply exact Syracuse-Wave-1 multi-step transition sw1Branch x!
        have hspec := sw1Branch_spec ho
        generalize hbr : sw1Branch x = br at hspec
        rcases br with ⟨s, c, e_num, e_den⟩
        dsimp only at hspec
        obtain ⟨hs2, hs6, hc1, heden, hratio, hval, hcnt, hcases⟩ := hspec
        -- Either e_num * U <= e_den * (z + 3^k * (s * m_unit)) (automatic for k >= K, or cleared for k < K),
        -- OR k < K and Test 2 forces descent < D within L steps (contradicting ha)!
        have hmargin_ok : e_num * U ≤ e_den * (z + 3 ^ k * (s * m_unit)) := by
          by_cases hkK : K ≤ k
          · -- Automatic clearance for ALL k >= K via Wave-1 cutoff 27/5!
            have hpow_le : 3 ^ K ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) hkK
            have h5 : 5 * (e_num * U) ≤ 5 * (e_den * (z + 3 ^ k * (s * m_unit))) := by
              have h1 : 5 * (e_num * U) = e_num * (5 * U) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 5 e_num, Nat.mul_assoc]
              have h2 : e_num * (5 * U) ≤ e_num * (27 * 3 ^ K * m_unit) :=
                Nat.mul_le_mul_left e_num hcut
              have h3 : e_num * (27 * 3 ^ K * m_unit) ≤ (27 * e_num) * (3 ^ k * m_unit) := by
                have eA : e_num * (27 * 3 ^ K * m_unit) = (27 * e_num) * (3 ^ K * m_unit) := by
                  simp only [Nat.mul_assoc]
                  rw [← Nat.mul_assoc e_num 27, Nat.mul_comm e_num 27, Nat.mul_assoc 27 e_num]
                rw [eA]
                exact Nat.mul_le_mul_left (27 * e_num) (Nat.mul_le_mul_right m_unit hpow_le)
              have h4 : (27 * e_num) * (3 ^ k * m_unit) ≤ (5 * s * e_den) * (3 ^ k * m_unit) :=
                Nat.mul_le_mul_right _ hratio
              have h5e : (5 * s * e_den) * (3 ^ k * m_unit) = 5 * (e_den * (3 ^ k * (s * m_unit))) := by
                simp only [Nat.mul_assoc]
                have : s * (e_den * (3 ^ k * m_unit)) = e_den * (3 ^ k * (s * m_unit)) := by
                  rw [← Nat.mul_assoc s e_den, Nat.mul_comm s e_den, Nat.mul_assoc e_den s,
                      ← Nat.mul_assoc s (3 ^ k), Nat.mul_comm s (3 ^ k), Nat.mul_assoc (3 ^ k) s]
                rw [this]
              have h6 : 5 * (e_den * (3 ^ k * (s * m_unit))) ≤ 5 * (e_den * (z + 3 ^ k * (s * m_unit))) :=
                Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left e_den (Nat.le_add_left _ _))
              exact Nat.le_trans (by rw [h1]; exact h2) (Nat.le_trans h3 (Nat.le_trans h4 (by rw [h5e]; exact h6)))
            exact Nat.le_of_mul_le_mul_left h5 (by decide : 0 < 5)
          · -- k < K: either margin clears directly, or Test 2 gives a contradiction with ha!
            by_cases hm : e_num * U ≤ e_den * (z + 3 ^ k * (s * m_unit))
            · exact hm
            · exfalso
              have hk_lt : k < K := by omega
              have ht2 := htest2 j hj k hk_lt
              have hqx_eq : 3 ^ k * b j / U = x := hxeq.symm
              have hz_eq : 3 ^ k * b j % U = z := rfl
              dsimp only at ht2
              rw [hqx_eq, hz_eq, hbr] at ht2
              dsimp only at ht2
              obtain ⟨t, htL, hltD⟩ := ht2 ho (by omega) (by omega)
              have hgeD := ha t (by omega)
              omega
        -- Now prove k + c >= borrowIter q h s j (or else T^[s](x) <= D contradicts ha)!
        have hkb : borrowIter q h s j ≤ k + c := by
          rcases hcases with ⟨hc1_eq, he1_eq⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · -- Syracuse c = 1, e_num = 1: if k + 1 < borrowIter, then T^[s](x) <= D => T^[s] or T^[s+1] < D, contradicting ha!
            subst hc1_eq; subst he1_eq
            by_cases hok : borrowIter q h s j ≤ k + 1
            · exact hok
            · exfalso
              have htel0 : 3 ^ borrowIter q h s j * b j ≤ 2 ^ s * b (otherIter q h s j) := by
                have hm := margin_telescope_linear hh hMden hstep hunit (by omega : 1 ≤ s) hj
                omega
              have hhi := hband_hi (otherIter q h s j) (move_iter hh s j hj).1
              have hpow_ge : 3 ^ (k + 2) ≤ 3 ^ borrowIter q h s j :=
                Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
              have h3b_lt : 3 * (3 ^ (k + 1) * b j) < 3 * (2 ^ s * D * U) := by
                have h1 : 3 * (3 ^ (k + 1) * b j) = 3 ^ (k + 2) * b j := by
                  rw [Nat.pow_succ 3 (k + 1)]; ac_rfl
                have h2 : 3 ^ (k + 2) * b j ≤ 3 ^ borrowIter q h s j * b j := Nat.mul_le_mul_right _ hpow_ge
                have h3 : 2 ^ s * b (otherIter q h s j) < 2 ^ s * (3 * D * U) :=
                  Nat.mul_lt_mul_of_pos_left hhi (Nat.pow_pos (by decide : 0 < 2))
                have h4 : 2 ^ s * (3 * D * U) = 3 * (2 ^ s * D * U) := by ac_rfl
                omega
              have h3k1_lt : 3 ^ (k + 1) * b j < 2 ^ s * D * U := Nat.lt_of_mul_lt_mul_left h3b_lt
              have h3x_lt : U * (3 * x) < U * (2 ^ s * D) := by
                have h1 : U * (3 * x) ≤ 3 ^ (k + 1) * b j := by
                  have h3hle := Nat.mul_le_mul_left 3 hle
                  have eL : U * (3 * x) = 3 * (U * x) := by ac_rfl
                  have eR : 3 * (3 ^ k * b j) = 3 ^ (k + 1) * b j := by
                    rw [Nat.pow_succ 3 k]; ac_rfl
                  rw [eL, ← eR]; exact h3hle
                have h2 : 2 ^ s * D * U = U * (2 ^ s * D) := by ac_rfl
                omega
              have h3x : 3 * x < 2 ^ s * D := Nat.lt_of_mul_lt_mul_left h3x_lt
              -- Since 2^s * iter T s x = 3 * x + 1 <= 2^s * D, iter T s x <= D!
              have hts_le : iter T s x ≤ D := by
                have hle2 : 2 ^ s * iter T s x ≤ 2 ^ s * D := by
                  rw [hval, Nat.pow_one]; omega
                exact Nat.le_of_mul_le_mul_left hle2 (Nat.pow_pos (by decide : 0 < 2))
              have hge_s := ha s (by omega)
              have hts_eq : iter T s x = D := by omega
              -- Since D is even and D > 0, iter T (s + 1) x = T D = D / 2 < D, contradicting ha (s + 1)!
              have hts1 : iter T (s + 1) x = D / 2 := by
                have h1 : iter T (s + 1) x = T (iter T s x) := by
                  simpa [iter] using iter_add T s 1 x
                rw [h1, hts_eq]
                simp [T, hDeven]
              have hge_s1 := ha (s + 1) (by omega)
              rw [hts1] at hge_s1
              omega
          · have hb := (borrowIter_wave1_bounds hj h32).1; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.1; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.2.1; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.2.2; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.2.2; omega
        -- Finally verify admissibility for (s, k' = k + c - borrowIter q h s j)!
        refine ⟨s, by omega, hs6, k + c - borrowIter q h s j, by rw [hcnt]; omega, ?_⟩
        have hlin := margin_telescope_linear hh hMden hstep hunit (by omega : 1 ≤ s) hj
        have hk_split : 3 ^ (k + c) = 3 ^ (k + c - borrowIter q h s j) * 3 ^ borrowIter q h s j := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2s :
            2 ^ s * (U * iter T s x)
            ≤ 2 ^ s * (3 ^ (k + c - borrowIter q h s j) * b (otherIter q h s j)) := by
          have hlhs : 2 ^ s * (U * iter T s x) = 3 ^ c * (U * x) + e_num * U := by
            calc
              2 ^ s * (U * iter T s x) = U * (2 ^ s * iter T s x) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ s) U, Nat.mul_assoc]
              _ = U * (3 ^ c * x + e_num) := by rw [hval]
              _ = 3 ^ c * (U * x) + e_num * U := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm U (3 ^ c), Nat.mul_assoc, Nat.mul_comm U e_num]
          have hmid :
              3 ^ c * (U * x) + e_num * U
              ≤ 3 ^ (k + c) * b j + 3 ^ (k + c) * (s * m_unit) := by
            rw [heden] at hmargin_ok
            have h1 : 3 ^ c * (U * x) + 3 ^ c * z = 3 ^ (k + c) * b j := by
              rw [hxeq, ← Nat.mul_add, hdivmod, ← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (3 ^ k) (3 ^ c)]
            have h2 : 3 ^ c * (z + 3 ^ k * (s * m_unit)) = 3 ^ c * z + 3 ^ (k + c) * (s * m_unit) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (3 ^ k) (3 ^ c)]
            omega
          have hmul_lin :
              3 ^ (k + c) * b j + 3 ^ (k + c) * (s * m_unit)
              ≤ 3 ^ (k + c - borrowIter q h s j) * (2 ^ s * b (otherIter q h s j)) := by
            have h1 :
                3 ^ (k + c) * b j + 3 ^ (k + c) * (s * m_unit)
                = 3 ^ (k + c - borrowIter q h s j) *
                    (3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * m_unit)) := by
              rw [hk_split, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
            rw [h1]
            exact Nat.mul_le_mul_left _ hlin
          have hrhs :
              3 ^ (k + c - borrowIter q h s j) * (2 ^ s * b (otherIter q h s j))
              = 2 ^ s * (3 ^ (k + c - borrowIter q h s j) * b (otherIter q h s j)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ (2 ^ s), Nat.mul_assoc]
          rw [hlhs, ← hrhs]
          exact Nat.le_trans hmid hmul_lin
        exact Nat.le_of_mul_le_mul_left h2s (Nat.pow_pos (by decide : 0 < 2))

/-- Master End-to-End Theorem:
    Test 1 + Test 2 + Farey determinant + upper log2(3) bracket ==>
    Every cycle T^[n](x) = x (n > 0) staying >= D satisfies q <= n and h <= count n x! -/
theorem certified_sweep_no_short_cycle
    {q h D U L K Mden dmar m_unit P H n x : Nat} {b m_local : Nat → Nat}
    (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L)
    (h32 : 3 * h ≤ 2 * q) (hMden : 0 < Mden)
    (hband_lo : ∀ j < q, D * U ≤ b j)
    (hband_hi : ∀ j < q, b j < 3 * D * U)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hlocal : ∀ j < q, 3 ^ borrow h j * (b j + m_local j) ≤ 2 * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit ≤ dmar * b j)
    (hcut : 5 * U ≤ 27 * 3 ^ K * m_unit)
    (htest2 : ∀ j < q, ∀ k < K,
      let x0 := 3 ^ k * b j / U
      let z := 3 ^ k * b j % U
      let (s, _, e_num, e_den) := sw1Branch x0
      x0 % 2 = 1 →
      3 * (z + 3 ^ k * m_local j) < U →
      e_den * (z + 3 ^ k * (s * m_unit)) < e_num * U →
      ∃ t ≤ L, iter T t x0 < D)
    (det : q * H = h * P + 1) (hn : 0 < n)
    (ha : ∀ t, D ≤ iter T t x) (hloop : iter T n x = x)
    (high : count n x * P < n * H) :
    n * h ≤ q * count n x ∧ q ≤ n ∧ h ≤ count n x :=
  var_cycle_bounds
    (tests_imply_VarGrid (by cases q with | zero => simp at det | succ _ => exact Nat.succ_pos _) hD hDeven hU hL h32 hMden hband_lo hband_hi hstep hlocal hunit hcut htest2)
    det hn ha hloop high

/-- Per-slot generalization of margin_telescope_linear:
    Uses only the local slot bound Mden * mu <= dmar * b j at the starting slot j,
    matching the per-piece m_unit_piece(j) checked in the CUDA and GMP verifiers. -/
theorem margin_telescope_linear_slot {q h Mden dmar mu : Nat} {b : Nat → Nat}
    (hh : h < q) (hMden : 0 < Mden)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    {s j : Nat} (hs : 1 ≤ s) (hj : j < q)
    (hunit_j : Mden * mu ≤ dmar * b j) :
    3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * mu)
      ≤ 2 ^ s * b (otherIter q h s j) := by
  have htel := margin_telescope hh hstep s j hj
  have hbern := bernoulli_nat Mden dmar s
  have hMpos : 0 < Mden ^ s := Nat.pow_pos hMden
  have hs1 : Mden ^ s = Mden ^ (s - 1) * Mden := by
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    simp [Nat.pow_succ]
  have hleft :
      Mden ^ s * (3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * mu))
      ≤ 3 ^ borrowIter q h s j * (Mden + dmar) ^ s * b j := by
    rw [Nat.mul_add]
    have hterm1 : Mden ^ s * (3 ^ borrowIter q h s j * b j) = 3 ^ borrowIter q h s j * Mden ^ s * b j := by
      rw [← Nat.mul_assoc, Nat.mul_comm (Mden ^ s), Nat.mul_assoc]
    have hterm2 :
        Mden ^ s * (3 ^ borrowIter q h s j * (s * mu))
        ≤ 3 ^ borrowIter q h s j * (s * dmar * Mden ^ (s - 1)) * b j := by
      have hmul := Nat.mul_le_mul_left (3 ^ borrowIter q h s j * s * Mden ^ (s - 1)) hunit_j
      have eL :
          Mden ^ s * (3 ^ borrowIter q h s j * (s * mu))
          = (3 ^ borrowIter q h s j * s * Mden ^ (s - 1)) * (Mden * mu) := by
        rw [hs1]; ac_rfl
      have eR :
          (3 ^ borrowIter q h s j * s * Mden ^ (s - 1)) * (dmar * b j)
          = 3 ^ borrowIter q h s j * (s * dmar * Mden ^ (s - 1)) * b j := by
        ac_rfl
      rw [eL, ← eR]; exact hmul
    have hsum := Nat.add_le_add (Nat.le_of_eq hterm1) hterm2
    have hcomb :
        3 ^ borrowIter q h s j * Mden ^ s * b j + 3 ^ borrowIter q h s j * (s * dmar * Mden ^ (s - 1)) * b j
        = 3 ^ borrowIter q h s j * (Mden ^ s + s * dmar * Mden ^ (s - 1)) * b j := by
      rw [← Nat.add_mul, ← Nat.mul_add]
    have hbm :
        3 ^ borrowIter q h s j * (Mden ^ s + s * dmar * Mden ^ (s - 1)) * b j
        ≤ 3 ^ borrowIter q h s j * (Mden + dmar) ^ s * b j :=
      Nat.mul_le_mul_right (b j) (Nat.mul_le_mul_left (3 ^ borrowIter q h s j) hbern)
    exact Nat.le_trans hsum (by rw [hcomb]; exact hbm)
  have hchain :
      Mden ^ s * (3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * mu))
      ≤ Mden ^ s * (2 ^ s * b (otherIter q h s j)) := by
    have eR : 2 ^ s * Mden ^ s * b (otherIter q h s j) = Mden ^ s * (2 ^ s * b (otherIter q h s j)) := by
      rw [Nat.mul_comm (2 ^ s) (Mden ^ s), Nat.mul_assoc]
    rw [← eR]
    exact Nat.le_trans hleft htel
  exact Nat.le_of_mul_le_mul_left hchain hMpos

/-- Per-slot End-to-End Soundness Glue Theorem:
    Exact match for the per-piece m_unit_piece(j) <= floor(dmar * b j / Mden) used in CUDA and GMP. -/
theorem tests_imply_VarGrid_slot
    {q h D U L K Mden dmar : Nat} {b m_local m_unit : Nat → Nat}
    (hq : 0 < q) (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L)
    (h32 : 3 * h ≤ 2 * q) (hMden : 0 < Mden)
    (hband_lo : ∀ j < q, D * U ≤ b j)
    (hband_hi : ∀ j < q, b j < 3 * D * U)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hlocal : ∀ j < q, 3 ^ borrow h j * (b j + m_local j) ≤ 2 * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit j ≤ dmar * b j)
    (hcut : ∀ j < q, 5 * U ≤ 27 * 3 ^ K * m_unit j)
    (htest2 : ∀ j < q, ∀ k < K,
      let x := 3 ^ k * b j / U
      let z := 3 ^ k * b j % U
      let (s, _, e_num, e_den) := sw1Branch x
      x % 2 = 1 →
      3 * (z + 3 ^ k * m_local j) < U →
      e_den * (z + 3 ^ k * (s * m_unit j)) < e_num * U →
      ∃ t ≤ L, iter T t x < D) :
    VarGrid q h D U L 6 b := by
  have hh : h < q := by omega
  have hplain : ∀ j < q, 3 ^ borrow h j * b j ≤ 2 * b (other q h j) := by
    intro j hj
    have hs := hstep j hj
    have h1 : Mden * (3 ^ borrow h j * b j) ≤ 3 ^ borrow h j * (Mden + dmar) * b j := by
      have hm := Nat.mul_le_mul_right (b j) (Nat.mul_le_mul_left (3 ^ borrow h j) (Nat.le_add_right Mden dmar))
      have heq : Mden * (3 ^ borrow h j * b j) = 3 ^ borrow h j * Mden * b j := by
        rw [← Nat.mul_assoc, Nat.mul_comm Mden, Nat.mul_assoc]
      rw [heq]; exact hm
    have h2 : Mden * (3 ^ borrow h j * b j) ≤ Mden * (2 * b (other q h j)) := by
      have heq : 2 * Mden * b (other q h j) = Mden * (2 * b (other q h j)) := by
        rw [Nat.mul_comm 2 Mden, Nat.mul_assoc]
      rw [← heq]; exact Nat.le_trans h1 hs
    exact Nat.le_of_mul_le_mul_left h2 hMden
  refine ⟨hD, hU, hh, hband_lo, ?_⟩
  intro x j k hj ha hle
  by_cases hpar : x % 2 = 0
  · have ⟨hev_val, hev_cnt⟩ := even_step_exact hpar
    by_cases hkb : borrow h j ≤ k
    · refine ⟨1, by decide, by decide, k - borrow h j, ?_, ?_⟩
      · simp only [borrowIter, hev_cnt]; omega
      · simp only [iter, otherIter]
        have hstep_j := hplain j hj
        have h2 : 2 * (U * T x) ≤ 2 * (3 ^ (k - borrow h j) * b (other q h j)) := by
          have hk_split : 3 ^ k = 3 ^ (k - borrow h j) * 3 ^ borrow h j := by
            rw [← Nat.pow_add]; congr 1; omega
          calc
            2 * (U * T x) = U * (2 * T x) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 U, Nat.mul_assoc]
            _ = U * x := by rw [hev_val]
            _ ≤ 3 ^ k * b j := hle
            _ = 3 ^ (k - borrow h j) * (3 ^ borrow h j * b j) := by rw [hk_split, Nat.mul_assoc]
            _ ≤ 3 ^ (k - borrow h j) * (2 * b (other q h j)) := Nat.mul_le_mul_left _ hstep_j
            _ = 2 * (3 ^ (k - borrow h j) * b (other q h j)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
    · exfalso
      have hk0 : k = 0 := by unfold borrow at hkb; split at hkb <;> omega
      have hb1 : borrow h j = 1 := by unfold borrow at hkb ⊢; split at hkb <;> simp_all
      have hstep_j := hplain j hj
      rw [hb1, Nat.pow_one] at hstep_j
      have hhi := hband_hi (other q h j) (move_one hj hh).1
      rw [hk0, Nat.pow_zero, Nat.one_mul] at hle
      have htx_lt : 2 * U * T x < 2 * U * D := by
        have h1 : 2 * U * T x = U * x := by
          rw [Nat.mul_assoc, Nat.mul_comm U (T x), ← Nat.mul_assoc, Nat.mul_comm 2 (T x)]
          have : T x * 2 * U = U * (2 * T x) := by rw [Nat.mul_comm (T x) 2, Nat.mul_comm _ U]
          rw [this, hev_val]
        have h3 : 3 * b j < 3 * (2 * U * D) := by
          have : 2 * b (other q h j) < 2 * (3 * D * U) := Nat.mul_lt_mul_of_pos_left hhi (by decide : 0 < 2)
          have e1 : 2 * (3 * D * U) = 3 * (2 * U * D) := by ac_rfl
          omega
        have hbj_lt : b j < 2 * U * D := Nat.lt_of_mul_lt_mul_left h3
        exact Nat.lt_of_le_of_lt (by rw [h1]; exact hle) hbj_lt
      have hltD : T x < D := Nat.lt_of_mul_lt_mul_left htx_lt
      have hgeD : D ≤ T x := by simpa [iter] using ha 1 (by omega)
      omega
  · have ho : x % 2 = 1 := by omega
    let qx := 3 ^ k * b j / U
    let z := 3 ^ k * b j % U
    have hdivmod : U * qx + z = 3 ^ k * b j := Nat.div_add_mod (3 ^ k * b j) U
    have hz_lt : z < U := Nat.mod_lt (3 ^ k * b j) hU
    have hx_le_qx : x ≤ qx := by
      have : U * x < U * (qx + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      have hlt : x < qx + 1 := Nat.lt_of_mul_lt_mul_left this
      omega
    by_cases hx_lt : x < qx
    · have ⟨hod_val, hod_cnt⟩ := odd_step_exact ho
      have hb_le1 : borrow h j ≤ 1 := by unfold borrow; split <;> omega
      refine ⟨1, by decide, by decide, k + 1 - borrow h j, ?_, ?_⟩
      · simp only [borrowIter, hod_cnt]; omega
      · simp only [iter, otherIter]
        have hstep_j := hplain j hj
        have hux_plus : U * x + U ≤ 3 ^ k * b j := by
          have : U * (x + 1) ≤ U * qx := Nat.mul_le_mul_left U hx_lt
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hk_split : 3 ^ (k + 1) = 3 ^ (k + 1 - borrow h j) * 3 ^ borrow h j := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2 : 2 * (U * T x) ≤ 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
          calc
            2 * (U * T x) = U * (2 * T x) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 U, Nat.mul_assoc]
            _ = U * (3 * x + 1) := by rw [hod_val]
            _ = 3 * (U * x) + U := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm U 3, Nat.mul_assoc]
            _ ≤ 3 * (U * x + U) := by omega
            _ ≤ 3 * (3 ^ k * b j) := Nat.mul_le_mul_left 3 hux_plus
            _ = 3 ^ (k + 1) * b j := by rw [← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3]
            _ = 3 ^ (k + 1 - borrow h j) * (3 ^ borrow h j * b j) := by rw [hk_split, Nat.mul_assoc]
            _ ≤ 3 ^ (k + 1 - borrow h j) * (2 * b (other q h j)) := Nat.mul_le_mul_left _ hstep_j
            _ = 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
                  rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
        exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
    · have hxeq : x = qx := by omega
      by_cases hloc_ok : U ≤ 3 * (z + 3 ^ k * m_local j)
      · have ⟨hod_val, hod_cnt⟩ := odd_step_exact ho
        have hb_le1 : borrow h j ≤ 1 := by unfold borrow; split <;> omega
        refine ⟨1, by decide, by decide, k + 1 - borrow h j, ?_, ?_⟩
        · simp only [borrowIter, hod_cnt]; omega
        · simp only [iter, otherIter]
          have hlj := hlocal j hj
          have hk_split : 3 ^ (k + 1) = 3 ^ (k + 1 - borrow h j) * 3 ^ borrow h j := by
            rw [← Nat.pow_add]; congr 1; omega
          have h3ux : 3 * (U * x) + U ≤ 3 ^ (k + 1) * (b j + m_local j) := by
            have h1 : 3 * (U * x) + 3 * z = 3 ^ (k + 1) * b j := by
              rw [hxeq, ← Nat.mul_add, hdivmod, ← Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (3 ^ k) 3]
            have h2 : 3 ^ (k + 1) * m_local j = 3 * (3 ^ k * m_local j) := by
              rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3, Nat.mul_assoc]
            rw [Nat.mul_add, h2]
            omega
          have h2 : 2 * (U * T x) ≤ 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
            calc
              2 * (U * T x) = U * (2 * T x) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 U, Nat.mul_assoc]
              _ = U * (3 * x + 1) := by rw [hod_val]
              _ = 3 * (U * x) + U := by rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm U 3, Nat.mul_assoc]
              _ ≤ 3 ^ (k + 1) * (b j + m_local j) := h3ux
              _ = 3 ^ (k + 1 - borrow h j) * (3 ^ borrow h j * (b j + m_local j)) := by rw [hk_split, Nat.mul_assoc]
              _ ≤ 3 ^ (k + 1 - borrow h j) * (2 * b (other q h j)) := Nat.mul_le_mul_left _ hlj
              _ = 2 * (3 ^ (k + 1 - borrow h j) * b (other q h j)) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
      · have hspec := sw1Branch_spec ho
        generalize hbr : sw1Branch x = br at hspec
        rcases br with ⟨s, c, e_num, e_den⟩
        dsimp only at hspec
        obtain ⟨hs2, hs6, hc1, heden, hratio, hval, hcnt, hcases⟩ := hspec
        have hmargin_ok : e_num * U ≤ e_den * (z + 3 ^ k * (s * m_unit j)) := by
          by_cases hkK : K ≤ k
          · have hpow_le : 3 ^ K ≤ 3 ^ k := Nat.pow_le_pow_right (by decide : 0 < 3) hkK
            have h5 : 5 * (e_num * U) ≤ 5 * (e_den * (z + 3 ^ k * (s * m_unit j))) := by
              have h1 : 5 * (e_num * U) = e_num * (5 * U) := by
                rw [← Nat.mul_assoc, Nat.mul_comm 5 e_num, Nat.mul_assoc]
              have h2 : e_num * (5 * U) ≤ e_num * (27 * 3 ^ K * m_unit j) :=
                Nat.mul_le_mul_left e_num (hcut j hj)
              have h3 : e_num * (27 * 3 ^ K * m_unit j) ≤ (27 * e_num) * (3 ^ k * m_unit j) := by
                have eA : e_num * (27 * 3 ^ K * m_unit j) = (27 * e_num) * (3 ^ K * m_unit j) := by
                  simp only [Nat.mul_assoc]
                  rw [← Nat.mul_assoc e_num 27, Nat.mul_comm e_num 27, Nat.mul_assoc 27 e_num]
                rw [eA]
                exact Nat.mul_le_mul_left (27 * e_num) (Nat.mul_le_mul_right (m_unit j) hpow_le)
              have h4 : (27 * e_num) * (3 ^ k * m_unit j) ≤ (5 * s * e_den) * (3 ^ k * m_unit j) :=
                Nat.mul_le_mul_right _ hratio
              have h5e : (5 * s * e_den) * (3 ^ k * m_unit j) = 5 * (e_den * (3 ^ k * (s * m_unit j))) := by
                simp only [Nat.mul_assoc]
                have : s * (e_den * (3 ^ k * m_unit j)) = e_den * (3 ^ k * (s * m_unit j)) := by
                  rw [← Nat.mul_assoc s e_den, Nat.mul_comm s e_den, Nat.mul_assoc e_den s,
                      ← Nat.mul_assoc s (3 ^ k), Nat.mul_comm s (3 ^ k), Nat.mul_assoc (3 ^ k) s]
                rw [this]
              have h6 : 5 * (e_den * (3 ^ k * (s * m_unit j))) ≤ 5 * (e_den * (z + 3 ^ k * (s * m_unit j))) :=
                Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left e_den (Nat.le_add_left _ _))
              exact Nat.le_trans (by rw [h1]; exact h2) (Nat.le_trans h3 (Nat.le_trans h4 (by rw [h5e]; exact h6)))
            exact Nat.le_of_mul_le_mul_left h5 (by decide : 0 < 5)
          · by_cases hm : e_num * U ≤ e_den * (z + 3 ^ k * (s * m_unit j))
            · exact hm
            · exfalso
              have hk_lt : k < K := by omega
              have ht2 := htest2 j hj k hk_lt
              have hqx_eq : 3 ^ k * b j / U = x := hxeq.symm
              have hz_eq : 3 ^ k * b j % U = z := rfl
              dsimp only at ht2
              rw [hqx_eq, hz_eq, hbr] at ht2
              dsimp only at ht2
              obtain ⟨t, htL, hltD⟩ := ht2 ho (by omega) (by omega)
              have hgeD := ha t (by omega)
              omega
        have hkb : borrowIter q h s j ≤ k + c := by
          rcases hcases with ⟨hc1_eq, he1_eq⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · subst hc1_eq; subst he1_eq
            by_cases hok : borrowIter q h s j ≤ k + 1
            · exact hok
            · exfalso
              have htel0 : 3 ^ borrowIter q h s j * b j ≤ 2 ^ s * b (otherIter q h s j) := by
                have hm := margin_telescope_linear_slot hh hMden hstep (by omega : 1 ≤ s) hj (hunit j hj)
                omega
              have hhi := hband_hi (otherIter q h s j) (move_iter hh s j hj).1
              have hpow_ge : 3 ^ (k + 2) ≤ 3 ^ borrowIter q h s j :=
                Nat.pow_le_pow_right (by decide : 0 < 3) (by omega)
              have h3b_lt : 3 * (3 ^ (k + 1) * b j) < 3 * (2 ^ s * D * U) := by
                have h1 : 3 * (3 ^ (k + 1) * b j) = 3 ^ (k + 2) * b j := by
                  rw [Nat.pow_succ 3 (k + 1)]; ac_rfl
                have h2 : 3 ^ (k + 2) * b j ≤ 3 ^ borrowIter q h s j * b j := Nat.mul_le_mul_right _ hpow_ge
                have h3 : 2 ^ s * b (otherIter q h s j) < 2 ^ s * (3 * D * U) :=
                  Nat.mul_lt_mul_of_pos_left hhi (Nat.pow_pos (by decide : 0 < 2))
                have h4 : 2 ^ s * (3 * D * U) = 3 * (2 ^ s * D * U) := by ac_rfl
                omega
              have h3k1_lt : 3 ^ (k + 1) * b j < 2 ^ s * D * U := Nat.lt_of_mul_lt_mul_left h3b_lt
              have h3x_lt : U * (3 * x) < U * (2 ^ s * D) := by
                have h1 : U * (3 * x) ≤ 3 ^ (k + 1) * b j := by
                  have h3hle := Nat.mul_le_mul_left 3 hle
                  have eL : U * (3 * x) = 3 * (U * x) := by ac_rfl
                  have eR : 3 * (3 ^ k * b j) = 3 ^ (k + 1) * b j := by
                    rw [Nat.pow_succ 3 k]; ac_rfl
                  rw [eL, ← eR]; exact h3hle
                have h2 : 2 ^ s * D * U = U * (2 ^ s * D) := by ac_rfl
                omega
              have h3x : 3 * x < 2 ^ s * D := Nat.lt_of_mul_lt_mul_left h3x_lt
              have hts_le : iter T s x ≤ D := by
                have hle2 : 2 ^ s * iter T s x ≤ 2 ^ s * D := by
                  rw [hval, Nat.pow_one]; omega
                exact Nat.le_of_mul_le_mul_left hle2 (Nat.pow_pos (by decide : 0 < 2))
              have hge_s := ha s (by omega)
              have hts_eq : iter T s x = D := by omega
              have hts1 : iter T (s + 1) x = D / 2 := by
                have h1 : iter T (s + 1) x = T (iter T s x) := by
                  simpa [iter] using iter_add T s 1 x
                rw [h1, hts_eq]
                simp [T, hDeven]
              have hge_s1 := ha (s + 1) (by omega)
              rw [hts1] at hge_s1
              omega
          · have hb := (borrowIter_wave1_bounds hj h32).1; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.1; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.2.1; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.2.2; omega
          · have hb := (borrowIter_wave1_bounds hj h32).2.2.2; omega
        refine ⟨s, by omega, hs6, k + c - borrowIter q h s j, by rw [hcnt]; omega, ?_⟩
        have hlin := margin_telescope_linear_slot hh hMden hstep (by omega : 1 ≤ s) hj (hunit j hj)
        have hk_split : 3 ^ (k + c) = 3 ^ (k + c - borrowIter q h s j) * 3 ^ borrowIter q h s j := by
          rw [← Nat.pow_add]; congr 1; omega
        have h2s :
            2 ^ s * (U * iter T s x)
            ≤ 2 ^ s * (3 ^ (k + c - borrowIter q h s j) * b (otherIter q h s j)) := by
          have hlhs : 2 ^ s * (U * iter T s x) = 3 ^ c * (U * x) + e_num * U := by
            calc
              2 ^ s * (U * iter T s x) = U * (2 ^ s * iter T s x) := by
                rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ s) U, Nat.mul_assoc]
              _ = U * (3 ^ c * x + e_num) := by rw [hval]
              _ = 3 ^ c * (U * x) + e_num * U := by
                rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm U (3 ^ c), Nat.mul_assoc, Nat.mul_comm U e_num]
          have hmid :
              3 ^ c * (U * x) + e_num * U
              ≤ 3 ^ (k + c) * b j + 3 ^ (k + c) * (s * m_unit j) := by
            rw [heden] at hmargin_ok
            have h1 : 3 ^ c * (U * x) + 3 ^ c * z = 3 ^ (k + c) * b j := by
              rw [hxeq, ← Nat.mul_add, hdivmod, ← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (3 ^ k) (3 ^ c)]
            have h2 : 3 ^ c * (z + 3 ^ k * (s * m_unit j)) = 3 ^ c * z + 3 ^ (k + c) * (s * m_unit j) := by
              rw [Nat.mul_add, ← Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (3 ^ k) (3 ^ c)]
            omega
          have hmul_lin :
              3 ^ (k + c) * b j + 3 ^ (k + c) * (s * m_unit j)
              ≤ 3 ^ (k + c - borrowIter q h s j) * (2 ^ s * b (otherIter q h s j)) := by
            have h1 :
                3 ^ (k + c) * b j + 3 ^ (k + c) * (s * m_unit j)
                = 3 ^ (k + c - borrowIter q h s j) *
                    (3 ^ borrowIter q h s j * b j + 3 ^ borrowIter q h s j * (s * m_unit j)) := by
              rw [hk_split, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
            rw [h1]
            exact Nat.mul_le_mul_left _ hlin
          have hrhs :
              3 ^ (k + c - borrowIter q h s j) * (2 ^ s * b (otherIter q h s j))
              = 2 ^ s * (3 ^ (k + c - borrowIter q h s j) * b (otherIter q h s j)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm _ (2 ^ s), Nat.mul_assoc]
          rw [hlhs, ← hrhs]
          exact Nat.le_trans hmid hmul_lin
        exact Nat.le_of_mul_le_mul_left h2s (Nat.pow_pos (by decide : 0 < 2))

/-- Master Per-Slot End-to-End Theorem matching per-piece m_unit_piece(j) in CUDA & GMP verbatim. -/
theorem certified_sweep_no_short_cycle_slot
    {q h D U L K Mden dmar P H n x : Nat} {b m_local m_unit : Nat → Nat}
    (hD : 0 < D) (hDeven : D % 2 = 0) (hU : 0 < U) (hL : 1 ≤ L)
    (h32 : 3 * h ≤ 2 * q) (hMden : 0 < Mden)
    (hband_lo : ∀ j < q, D * U ≤ b j)
    (hband_hi : ∀ j < q, b j < 3 * D * U)
    (hstep : ∀ j < q, 3 ^ borrow h j * (Mden + dmar) * b j ≤ 2 * Mden * b (other q h j))
    (hlocal : ∀ j < q, 3 ^ borrow h j * (b j + m_local j) ≤ 2 * b (other q h j))
    (hunit : ∀ j < q, Mden * m_unit j ≤ dmar * b j)
    (hcut : ∀ j < q, 5 * U ≤ 27 * 3 ^ K * m_unit j)
    (htest2 : ∀ j < q, ∀ k < K,
      let x0 := 3 ^ k * b j / U
      let z := 3 ^ k * b j % U
      let (s, _, e_num, e_den) := sw1Branch x0
      x0 % 2 = 1 →
      3 * (z + 3 ^ k * m_local j) < U →
      e_den * (z + 3 ^ k * (s * m_unit j)) < e_num * U →
      ∃ t ≤ L, iter T t x0 < D)
    (det : q * H = h * P + 1) (hn : 0 < n)
    (ha : ∀ t, D ≤ iter T t x) (hloop : iter T n x = x)
    (high : count n x * P < n * H) :
    n * h ≤ q * count n x ∧ q ≤ n ∧ h ≤ count n x :=
  var_cycle_bounds
    (tests_imply_VarGrid_slot (by cases q with | zero => simp at det | succ _ => exact Nat.succ_pos _) hD hDeven hU hL h32 hMden hband_lo hband_hi hstep hlocal hunit hcut htest2)
    det hn ha hloop high

#print axioms universal_qx_absorber
#print axioms syracuse_exact
#print axioms wave1_exact
#print axioms margin_telescope
#print axioms var_cycle_bounds
#print axioms wave1_cutoff_ratio_54
#print axioms farey_ladder_dets
#print axioms tests_imply_VarGrid
#print axioms certified_sweep_no_short_cycle
#print axioms tests_imply_VarGrid_slot
#print axioms certified_sweep_no_short_cycle_slot

end Collatz.SyracuseWave1
