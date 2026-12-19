import Mathlib

namespace Q484.CrystalFull
open Finset

theorem jetLabelSum {R K k : Type*} [CommRing R] [Field K] [Field k]
    (i : R →+* K) (π : R →+* k) (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (N : ℕ) (unit : IsUnit (N : R)) (x y : ℕ → R) (a c : R)
    (X Y : k) (hx : ∀ j, π (x j) = X) (hy : ∀ j, π (y j) = Y)
    (good : 2 * Y + π a * X + π c ≠ 0) (per : i (x N) = i (x 0))
    (u v : K) (chord : ∀ j, (v - i (y j)) * (i (x j) - i (x (j+1))) =
      (u - i (x j)) * (i (y j) + i (y (j+1)) + i a * i (x (j+1)) + i c)) :
    ∃ z : R, i z = u := by
  let d (j : ℕ) := y j + y (j+1) + a * x (j+1) + c
  let e (j : ℕ) := x j * d j - y j * (x j - x (j+1))
  have step (j : ℕ) : u * i (d j) = i (e j) + v * (i (x j) - i (x (j+1))) := by
    simp only [d,e,map_sub,map_mul,map_add]
    linear_combination -(chord j)
  have telescope (l : ℕ) : u * i (∑ j ∈ range l, d j) =
      i (∑ j ∈ range l, e j) + v * (i (x 0) - i (x l)) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,sum_range_succ,map_add i _ (d l),map_add i _ (e l),
        mul_add,ih,step l]
      ring
  have h := telescope N
  rw [per,sub_self,mul_zero,add_zero] at h
  have hd : IsUnit (∑ j ∈ range N, d j) := by
    apply localUnit
    have hn : (N : k) ≠ 0 := by simpa using (unit.map π).ne_zero
    simpa only [map_sum,d,map_add,map_mul,hx,hy,sum_const,card_range,nsmul_eq_mul,
      two_mul] using (show (N : k) * (2 * Y + π a * X + π c) ≠ 0 from mul_ne_zero hn good)
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hd
  refine ⟨(∑ j ∈ range N, e j) * z, ?_⟩
  rw [map_mul,← h,mul_assoc,← map_mul,hz,map_one,mul_one]

end Q484.CrystalFull
