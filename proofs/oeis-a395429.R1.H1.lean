import OMAReductions.R_oeis_a395429_R1
import Mathlib

-- Refutes step oeis-a395429.R1.H1 (`nineDistinct`): for no n > 1 do the leading decimal digits
-- of 1^n, ..., 9^n all differ. Only 2^n, 4^n = (2^n)^2, 5^n = 10^n / 2^n and 8^n = (2^n)^3 are used:
-- with u = 2^n / 10^p in [2, 5], the digits of 2^n, 4^n, 5^n, 8^n can't be distinct and all >= 2.

namespace OMA.A395429H1

open OMA.S_oeis_a395429


lemma lead_bounds {x : ℕ} (hx : 0 < x) :
    leading x * 10 ^ Nat.log 10 x ≤ x ∧ x < (leading x + 1) * 10 ^ Nat.log 10 x ∧
      1 ≤ leading x ∧ leading x ≤ 9 := by
  have hp : 0 < 10 ^ Nat.log 10 x := by positivity
  refine ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _), ?_, ?_⟩
  · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using Nat.pow_log_le_self 10 hx.ne')
  · have : leading x < 10 := (Nat.div_lt_iff_lt_mul hp).mpr
      (by simpa [pow_succ, Nat.mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 10) x)
    omega

lemma exp_lt {e f : ℕ} (h : 10 ^ e < 10 ^ f) : e < f :=
  (Nat.pow_lt_pow_iff_right (by norm_num)).mp h

/-- The real-variable core: with `u = 2^n / 10^p`, the leading digits of `2^n, 4^n, 5^n, 8^n`
cannot be pairwise distinct and all at least `2`. -/
lemma core (u : ℝ) (d2 d4 d5 d8 : ℕ) (c c' : ℝ)
    (h2a : (d2 : ℝ) ≤ u) (h5a : (d5 : ℝ) * u ≤ 10) (h5b : 10 < ((d5 : ℝ) + 1) * u)
    (h4a : (d4 : ℝ) * c ≤ u ^ 2) (h4b : u ^ 2 < ((d4 : ℝ) + 1) * c)
    (h8a : (d8 : ℝ) * c' ≤ u ^ 3) (h8b : u ^ 3 < ((d8 : ℝ) + 1) * c')
    (hc : c = 1 ∨ c = 10) (hc' : c' = 1 ∨ c' = 10 ∨ c' = 100)
    (g2 : 2 ≤ d2) (g4 : 2 ≤ d4) (g5 : 2 ≤ d5) (g8 : 2 ≤ d8) (l4 : d4 ≤ 9) (l8 : d8 ≤ 9)
    (n45 : d4 ≠ d5) (n28 : d2 ≠ d8) (n25 : d2 ≠ d5) (n58 : d5 ≠ d8) (hu2 : u ≠ 2) : False := by
  have G2 : (2 : ℝ) ≤ d2 := by exact_mod_cast g2
  have G4 : (2 : ℝ) ≤ d4 := by exact_mod_cast g4
  have G5 : (2 : ℝ) ≤ d5 := by exact_mod_cast g5
  have G8 : (2 : ℝ) ≤ d8 := by exact_mod_cast g8
  have L4 : (d4 : ℝ) ≤ 9 := by exact_mod_cast l4
  have L8 : (d8 : ℝ) ≤ 9 := by exact_mod_cast l8
  have hu0 : 2 ≤ u := G2.trans h2a
  have hu5 : u ≤ 5 := by nlinarith
  have hsq0 : 4 ≤ u ^ 2 := by nlinarith
  rcases hc' with rfl | rfl | rfl
  · -- the cube has no carry: u ^ 3 < 10, so u < 2.16
    have hu3 : u ^ 3 < 10 := by nlinarith
    have hsq : u ^ 2 < 5 := by nlinarith
    rcases hc with rfl | rfl
    · have b1 : d4 < 5 := by
        have : (d4 : ℝ) < 5 := by nlinarith
        exact_mod_cast this
      have b2 : 3 < d4 := by
        have : (3 : ℝ) < d4 := by nlinarith
        exact_mod_cast this
      have b3 : d5 ≤ 5 := by
        have : (d5 : ℝ) < 6 := by nlinarith
        have : d5 < 6 := by exact_mod_cast this
        omega
      have b4 : 3 < d5 := by
        by_contra h
        have h' : (d5 : ℝ) ≤ 3 := by exact_mod_cast (not_lt.mp h)
        have hu : 5 / 2 < u := by nlinarith
        nlinarith
      have b5 : d5 ≠ 5 := by
        rintro rfl
        apply hu2
        push_cast at h5a
        linarith
      omega
    · nlinarith
  · have hcube : 20 ≤ u ^ 3 := by nlinarith
    rcases hc with rfl | rfl
    · have hsq : u ^ 2 < 10 := by nlinarith
      have b1 : d5 < 4 := by
        by_contra h
        have h' : (4 : ℝ) ≤ d5 := by exact_mod_cast (not_lt.mp h)
        have hu : u ≤ 5 / 2 := by nlinarith
        nlinarith
      have b2 : 2 < d5 := by
        by_contra h
        have h' : (d5 : ℝ) ≤ 2 := by exact_mod_cast (not_lt.mp h)
        have hu : 10 / 3 < u := by nlinarith
        nlinarith
      have b3 : d8 < 4 := by
        by_contra h
        have h' : (4 : ℝ) ≤ d8 := by exact_mod_cast (not_lt.mp h)
        have hu : 4 < u := by nlinarith
        nlinarith
      have b4 : d2 < 4 := by
        by_contra h
        have h' : (4 : ℝ) ≤ d2 := by exact_mod_cast (not_lt.mp h)
        nlinarith
      omega
    · have b1 : d5 < 3 := by
        by_contra h
        have h' : (3 : ℝ) ≤ d5 := by exact_mod_cast (not_lt.mp h)
        have hu : u ≤ 10 / 3 := by nlinarith
        nlinarith
      have b2 : d4 < 3 := by
        by_contra h
        have h' : (3 : ℝ) ≤ d4 := by exact_mod_cast (not_lt.mp h)
        nlinarith
      omega
  · nlinarith

theorem not_nineDistinct : ¬ nineDistinct := by
  rintro ⟨n, hn, hinj⟩
  have hd : ∀ i j : ℕ, 1 ≤ i → i ≤ 9 → 1 ≤ j → j ≤ 9 → i ≠ j →
      leading (i ^ n) ≠ leading (j ^ n) :=
    fun i j h1 h2 h3 h4 hij h => hij (hinj ⟨h1, h2⟩ ⟨h3, h4⟩ h)
  have l1 : leading (1 ^ n) = 1 := by simp [leading]
  have e4 : 4 ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e8 : 8 ^ n = (2 ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e10 : 5 ^ n * 2 ^ n = 10 ^ n := by rw [← mul_pow]; norm_num
  have n12 := hd 1 2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n14 := hd 1 4 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n15 := hd 1 5 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n18 := hd 1 8 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n45 := hd 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n28 := hd 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n25 := hd 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have n58 := hd 5 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [l1] at n12 n14 n15 n18
  rw [e4] at n14 n45
  rw [e8] at n18 n28 n58
  set a := 2 ^ n with ha
  set b := 5 ^ n with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  obtain ⟨A2, B2, C2, D2⟩ := lead_bounds ha0
  obtain ⟨A4, B4, C4, D4⟩ := lead_bounds (show 0 < a ^ 2 by positivity)
  obtain ⟨A5, B5, C5, D5⟩ := lead_bounds hb0
  obtain ⟨A8, B8, C8, D8⟩ := lead_bounds (show 0 < a ^ 3 by positivity)
  set d2 := leading a
  set d4 := leading (a ^ 2)
  set d5 := leading b
  set d8 := leading (a ^ 3)
  set p := Nat.log 10 a
  set q := Nat.log 10 (a ^ 2)
  set r := Nat.log 10 b
  set s := Nat.log 10 (a ^ 3)
  have g2 : 2 ≤ d2 := by omega
  have g4 : 2 ≤ d4 := by omega
  have g5 : 2 ≤ d5 := by omega
  have g8 : 2 ≤ d8 := by omega
  have P0 : 0 < 10 ^ p := by positivity
  have R0 : 0 < 10 ^ r := by positivity
  -- 10 ^ p ≤ a < 10 ^ (p + 1), and likewise for the other powers
  have lo : ∀ {x d e : ℕ}, 1 ≤ d → d * 10 ^ e ≤ x → 10 ^ e ≤ x :=
    fun h1 h2 => le_trans (Nat.le_mul_of_pos_left _ h1) h2
  have hi : ∀ {x d e : ℕ}, d ≤ 9 → x < (d + 1) * 10 ^ e → x < 10 ^ (e + 1) :=
    fun h1 h2 => by rw [pow_succ, mul_comm]; exact lt_of_lt_of_le h2 (Nat.mul_le_mul_right _ (by omega))
  have pa1 : 10 ^ p ≤ a := lo C2 A2
  have pa2 : a < 10 ^ (p + 1) := hi D2 B2
  have pb1 : 2 * 10 ^ r ≤ b := le_trans (Nat.mul_le_mul_right _ g5) A5
  have pb2 : b < 10 ^ (r + 1) := hi D5 B5
  have pq1 : 10 ^ q ≤ a ^ 2 := lo C4 A4
  have pq2 : a ^ 2 < 10 ^ (q + 1) := hi D4 B4
  have ps1 : 10 ^ s ≤ a ^ 3 := lo C8 A8
  have ps2 : a ^ 3 < 10 ^ (s + 1) := hi D8 B8
  -- the exponents
  have hn' : n = p + r + 1 := by
    have h1 : 10 ^ (p + r) < 10 ^ n := by
      rw [← e10, pow_add]; nlinarith
    have h2 : 10 ^ n < 10 ^ (p + r + 2) := by
      rw [← e10, show p + r + 2 = (p + 1) + (r + 1) by ring, pow_add]
      rw [mul_comm b a]; exact Nat.mul_lt_mul'' pa2 pb2
    have := exp_lt h1
    have := exp_lt h2
    omega
  have hq : q = 2 * p ∨ q = 2 * p + 1 := by
    have h1 : 10 ^ (2 * p) < 10 ^ (q + 1) := by
      rw [pow_mul']; exact lt_of_le_of_lt (Nat.pow_le_pow_left pa1 2) pq2
    have h2 : 10 ^ q < 10 ^ (2 * p + 2) := by
      rw [show 2 * p + 2 = (p + 1) * 2 by ring, pow_mul]
      exact lt_of_le_of_lt pq1 (Nat.pow_lt_pow_left pa2 (by norm_num))
    have := exp_lt h1
    have := exp_lt h2
    omega
  have hs : s = 3 * p ∨ s = 3 * p + 1 ∨ s = 3 * p + 2 := by
    have h1 : 10 ^ (3 * p) < 10 ^ (s + 1) := by
      rw [pow_mul']; exact lt_of_le_of_lt (Nat.pow_le_pow_left pa1 3) ps2
    have h2 : 10 ^ s < 10 ^ (3 * p + 3) := by
      rw [show 3 * p + 3 = (p + 1) * 3 by ring, pow_mul]
      exact lt_of_le_of_lt ps1 (Nat.pow_lt_pow_left pa2 (by norm_num))
    have := exp_lt h1
    have := exp_lt h2
    omega
  -- the leading digit of 5 ^ n, seen from 2 ^ n
  have hab : b * a = 10 * 10 ^ p * 10 ^ r := by
    rw [e10, hn', pow_succ, pow_add]; ring
  have k5a : d5 * a ≤ 10 * 10 ^ p := by
    have : d5 * a * 10 ^ r ≤ 10 * 10 ^ p * 10 ^ r := by
      rw [← hab, show d5 * a * 10 ^ r = d5 * 10 ^ r * a by ring]
      exact Nat.mul_le_mul_right a A5
    exact Nat.le_of_mul_le_mul_right this R0
  have k5b : 10 * 10 ^ p < (d5 + 1) * a := by
    have : 10 * 10 ^ p * 10 ^ r < (d5 + 1) * a * 10 ^ r := by
      rw [← hab, show (d5 + 1) * a * 10 ^ r = (d5 + 1) * 10 ^ r * a by ring]
      exact Nat.mul_lt_mul_of_pos_right B5 ha0
    exact Nat.lt_of_mul_lt_mul_right this
  -- 2 ^ n is not 2 * 10 ^ p
  have hne : a ≠ 2 * 10 ^ p := by
    intro h
    rcases Nat.eq_zero_or_pos p with hp | hp
    · rw [hp, pow_zero, mul_one, ha] at h
      have : n = 1 := by
        have := Nat.pow_right_injective (le_refl 2) (h.trans (pow_one 2).symm)
        exact this
      omega
    · have h5 : 5 ∣ 2 ^ n := by
        rw [← ha, h]
        exact Dvd.dvd.mul_left (dvd_pow (by norm_num : 5 ∣ 10) hp.ne') 2
      have := (Nat.prime_five.dvd_of_dvd_pow h5)
      omega
  -- pass to the real number u = a / 10 ^ p
  set P : ℝ := (10 : ℝ) ^ p with hP
  have hP0 : 0 < P := by positivity
  set u : ℝ := (a : ℝ) / P with hu
  have hau : (a : ℝ) = u * P := by rw [hu]; field_simp
  have cast2 : ((10 ^ p : ℕ) : ℝ) = P := by push_cast; rfl
  obtain ⟨cQ, hcQ, hQ⟩ : ∃ c : ℝ, (c = 1 ∨ c = 10) ∧ (10 : ℝ) ^ q = c * P ^ 2 := by
    rcases hq with h | h
    · exact ⟨1, Or.inl rfl, by rw [h, hP, pow_mul']; ring⟩
    · exact ⟨10, Or.inr rfl, by rw [h, hP, pow_succ, pow_mul']; ring⟩
  obtain ⟨cS, hcS, hS⟩ : ∃ c : ℝ, (c = 1 ∨ c = 10 ∨ c = 100) ∧ (10 : ℝ) ^ s = c * P ^ 3 := by
    rcases hs with h | h | h
    · exact ⟨1, Or.inl rfl, by rw [h, hP, pow_mul']; ring⟩
    · exact ⟨10, Or.inr (Or.inl rfl), by rw [h, hP, pow_succ, pow_mul']; ring⟩
    · exact ⟨100, Or.inr (Or.inr rfl), by rw [h, hP, pow_add, pow_mul']; ring⟩
  have hP2 : 0 < P ^ 2 := by positivity
  have hP3 : 0 < P ^ 3 := by positivity
  have A4' : (d4 : ℝ) * 10 ^ q ≤ (u * P) ^ 2 := by rw [← hau]; exact_mod_cast A4
  have B4' : (u * P) ^ 2 < ((d4 : ℝ) + 1) * 10 ^ q := by rw [← hau]; exact_mod_cast B4
  have A8' : (d8 : ℝ) * 10 ^ s ≤ (u * P) ^ 3 := by rw [← hau]; exact_mod_cast A8
  have B8' : (u * P) ^ 3 < ((d8 : ℝ) + 1) * 10 ^ s := by rw [← hau]; exact_mod_cast B8
  rw [hQ, mul_pow] at A4' B4'
  rw [hS, mul_pow] at A8' B8'
  refine core u d2 d4 d5 d8 cQ cS ?_ ?_ ?_ ?_ ?_ ?_ ?_ hcQ hcS g2 g4 g5 g8 D4 D8 n45 n28 n25 n58 ?_
  · have : (d2 : ℝ) * P ≤ u * P := by rw [← hau, ← cast2]; exact_mod_cast A2
    exact le_of_mul_le_mul_right this hP0
  · have : (d5 : ℝ) * u * P ≤ 10 * P := by
      rw [mul_assoc, ← hau, ← cast2]; exact_mod_cast k5a
    exact le_of_mul_le_mul_right this hP0
  · have : 10 * P < ((d5 : ℝ) + 1) * u * P := by
      rw [mul_assoc, ← hau, ← cast2]; exact_mod_cast k5b
    exact lt_of_mul_lt_mul_right this hP0.le
  · exact le_of_mul_le_mul_right (by linarith) hP2
  · exact lt_of_mul_lt_mul_right (by linarith) hP2.le
  · exact le_of_mul_le_mul_right (by linarith) hP3
  · exact lt_of_mul_lt_mul_right (by linarith) hP3.le
  · intro h
    apply hne
    have : (a : ℝ) = 2 * P := by rw [hau, h]
    exact_mod_cast (show (a : ℝ) = ((2 * 10 ^ p : ℕ) : ℝ) by push_cast; rw [this])


end OMA.A395429H1

theorem OMA.disproof : ¬ (OMA.R_oeis_a395429_R1.H1) := OMA.A395429H1.not_nineDistinct
