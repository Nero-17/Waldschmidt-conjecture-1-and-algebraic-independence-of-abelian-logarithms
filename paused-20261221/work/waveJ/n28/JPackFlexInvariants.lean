import N28LongDisk
namespace Q484.N28
variable {K : Type*} [Field K] [CharZero K]

set_option maxHeartbeats 1200000 in
theorem flex_invariants (a r s t u : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0) :
    16*(1-a+a^2)/u^4 = (2*s/u)*((2*s/u)^3-24) ∧
    16*a^2*(a-1)^2/u^12 = (2*s/u)^3-27 := by
  constructor
  · have hc : s^4-6*s*t = 1-a+a^2 := by
      calc
        _ = (s^2)^2-3*(2*s*t) := by ring
        _ = _ := by rw [hs,hst]; ring
    rw [← hc]
    rw [div_pow]
    have hnum : 16*(s^4-6*s*t) = 2*s*((2*s)^3-24*u^3) := by rw [hu]; ring
    rw [hnum]
    field_simp
    <;> ring
  · have hdisc : a^2*(a-1)^2 = 4*s^3*t^3-27*t^4 := by
      calc
        _ = (s^2)^2*(2*s*t)^2 - 4*(2*s*t)^3 - 4*(s^2)^3*t^2 -
            27*(t^2)^2 + 18*s^2*(2*s*t)*t^2 := by
              rw [hst,hs,ht]
              ring
        _ = _ := by ring
    rw [mul_assoc (16 : K) (a^2),hdisc,div_pow,show u^12 = (u^3)^4 by ring,hu]
    have ht0 : t ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hu
      exact (pow_ne_zero 3 hu0) hu
    field_simp
    <;> ring

theorem flex_j (a r s t u j : K)
    (ht : t^2 = r*(r-1)*(r-a)) (hst : 2*s*t = 3*r^2-2*(1+a)*r+a)
    (hs : s^2 = 3*r-(1+a)) (hu : u^3 = 2*t) (hu0 : u ≠ 0)
    (he : j*a^2*(a-1)^2 = 256*(1-a+a^2)^3) :
    j*((2*s/u)^3-27) = (2*s/u)^3*((2*s/u)^3-24)^3 := by
  obtain ⟨hc,hd⟩ := flex_invariants a r s t u ht hst hs hu hu0
  rw [← mul_pow,← hc,← hd]
  calc
    _ = 16*(j*a^2*(a-1)^2)/u^12 := by ring
    _ = _ := by rw [he]; ring

end Q484.N28
