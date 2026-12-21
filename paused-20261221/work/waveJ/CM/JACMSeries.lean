import Mathlib

open Finset
namespace Q484.JointCrystal
variable {K : Type*} [Field K] [CharZero K]

-- Lines 1944–1953. The coefficients of the logarithmic derivative
-- are -b, -X, -Y/2, ... . The input equation is E' = (log E)' E.
def cmHpCauchy (a e : ℕ → K) (n : ℕ) : K :=
  ∑ i ∈ range (n + 1), a i * e (n - i)

theorem cmHpExp_rec (d e : ℕ → K)
    (h : ∀ n : ℕ, ((n : K) + 1) * e (n + 1) = cmHpCauchy d e n)
    (n : ℕ) :
    e (n + 1) = (d 0 * e n +
      ∑ i ∈ range n, d (i + 1) * e (n - (i + 1))) / ((n : K) + 1) := by
  have hn : (n : K) + 1 ≠ 0 := by
    exact_mod_cast (show n + 1 ≠ 0 from Nat.succ_ne_zero n)
  apply (eq_div_iff hn).2
  rw [mul_comm, h, cmHpCauchy, sum_range_succ']
  simp only [Nat.sub_zero, add_comm]

-- Line 1954 gives only a 0 = 1 for the scalar factor.
theorem cmHpProduct_three (a d e : ℕ → K) (b x y : K)
    (ha : a 0 = 1) (he : e 0 = 1)
    (hb : d 0 = -b) (hx : d 1 = -x) (hy : d 2 = -y / 2)
    (h : ∀ n : ℕ, ((n : K) + 1) * e (n + 1) = cmHpCauchy d e n) :
    cmHpCauchy a e 0 = 1 ∧
    cmHpCauchy a e 1 = a 1 - b ∧
    cmHpCauchy a e 2 = a 2 - b * a 1 + (b^2 - x) / 2 ∧
    cmHpCauchy a e 3 = a 3 - b * a 2 + a 1 * (b^2 - x) / 2 +
      (-b^3 + 3*b*x - y) / 6 := by
  have h1 : e 1 = -b := by
    simpa [cmHpCauchy, he, hb] using h 0
  have h2 : e 2 = (b^2 - x) / 2 := by
    have t := h 1
    norm_num [cmHpCauchy, sum_range_succ, he, hb, hx, h1] at t
    linear_combination t / 2
  have h3 : e 3 = (-b^3 + 3*b*x - y) / 6 := by
    have t := h 2
    norm_num [cmHpCauchy, sum_range_succ, he, hb, hx, hy, h1, h2] at t
    linear_combination t / 3
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [cmHpCauchy, sum_range_succ, ha, he, h1, h2, h3] <;> ring

end Q484.JointCrystal
