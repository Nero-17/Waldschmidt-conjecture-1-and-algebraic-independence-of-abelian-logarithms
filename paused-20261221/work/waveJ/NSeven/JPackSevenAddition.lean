import Mathlib

namespace Q484.PackSeven

theorem cross_lower_bound {K : Type*} [NormedField K]
    (h : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    {a b c d : K} {r : ℝ}
    (ha : r ≤ ‖a‖) (hb : ‖b‖ ≤ 1) (hd : ‖d‖ = 1)
    (hcross : ‖a * d - b * c‖ < r) : r ≤ ‖c‖ := by
  by_contra! hz
  have hsmall : ‖b * c‖ < r := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg c) hb) hz
  have hbig : r ≤ ‖a * d‖ := by rwa [norm_mul, hd, mul_one]
  have hu := h (a * d - b * c) (b * c)
  rw [sub_add_cancel] at hu
  exact (not_lt_of_ge hbig) (lt_of_le_of_lt hu (max_lt hcross hsmall))

variable {G V : Type*} [AddCommGroup G] [NormedAddCommGroup V]
    (u : G → V) (C : ℝ) (h0 : u 0 = 0)
    (hu : ∀ x y, ‖u (x + y) - u x - u y‖ ≤ C)
    (hmax : ∀ a b : V, ‖a + b‖ ≤ max ‖a‖ ‖b‖)

include h0 hu hmax in
theorem successive (n : ℕ) (x : G) : ‖u (n • x) - n • u x‖ ≤ C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0 0)
  induction n with
  | zero => simpa [h0] using hC
  | succ n ih =>
      rw [succ_nsmul, succ_nsmul]
      rw [show u (n • x + x) - (n • u x + u x) =
          (u (n • x + x) - u (n • x) - u x) +
          (u (n • x) - n • u x) by abel]
      exact (hmax _ _).trans (max_le (hu (n • x) x) ih)

include h0 hu hmax in
theorem relation (n j : ℕ) (x r : G) (he : n • x = j • r) :
    ‖n • u x‖ ≤ max C ‖u r‖ := by
  have hj : ∀ k : ℕ, ‖k • u r‖ ≤ ‖u r‖ := by
    intro k
    induction k with
    | zero => simpa using norm_nonneg (u r)
    | succ k ih =>
      rw [succ_nsmul]
      exact (hmax _ _).trans (max_le ih le_rfl)
  have hn : ‖n • u x - u (n • x)‖ ≤ C := by
    rw [norm_sub_rev]
    exact successive u C h0 hu hmax n x
  have hxr : ‖u (n • x)‖ ≤ max C ‖u r‖ := by
    rw [he]
    have h := (hmax (u (j • r) - j • u r) (j • u r)).trans
      (max_le_max (successive u C h0 hu hmax j r) (hj j))
    rwa [sub_add_cancel] at h
  have h := (hmax (n • u x - u (n • x)) (u (n • x))).trans
    (max_le (hn.trans (le_max_left C ‖u r‖)) hxr)
  rwa [sub_add_cancel] at h

include h0 hu hmax in
theorem unit_torsion (K : Type*) [NormedField K] [NormedSpace K V]
    (n : ℕ) (x : G) (hx : n • x = 0) (hunit : ‖(n : K)‖ = 1) :
    ‖u x‖ ≤ C := by
  have hb : ‖n • u x‖ ≤ C := by
    simpa [hx, h0] using successive u C h0 hu hmax n x
  rwa [← Nat.cast_smul_eq_nsmul K n (u x), norm_smul, hunit, one_mul] at hb

end Q484.PackSeven
