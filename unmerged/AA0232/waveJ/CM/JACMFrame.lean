import Mathlib

namespace Q484.JointCrystal

variable {K : Type*} [Field K]

-- u(q) is the analytic extension of s(exp_E q)/q.
def cmFrameScalar (σ₁ : K → K) (e : K → K) (z t q : K) : K :=
  σ₁ (z + q) / (σ₁ z * σ₁ q) * e (-t * q)

theorem cmFrame_clear (u σ₁ e : K → K) (z t q : K)
    (hz : z ≠ 0) (hp : z + q ≠ 0) (hu : u q ≠ 0) :
    (u q * ((z + q) / z) * cmFrameScalar σ₁ e z t q) *
      (z / (z + q)) * (u q)⁻¹ = cmFrameScalar σ₁ e z t q := by
  field_simp

theorem cmFrame_origin (σ₁ e : K → K) (q : K)
    (hσ : σ₁ 0 = 1) (he : e 0 = 1) (hq : σ₁ q ≠ 0) :
    cmFrameScalar σ₁ e 0 0 q = 1 := by
  simp [cmFrameScalar, hσ, he, div_self hq]

-- On the overlap, s(exp_E z)/s(exp_E q) leaves (z+q)/q times u(z).
theorem cmFrame_translate (u σ₁ e : K → K) (z t q : K)
    (hz : z ≠ 0) (hq : q ≠ 0) (hu : u q ≠ 0) :
    (u q * ((z + q) / z) * cmFrameScalar σ₁ e z t q) *
      ((z * u z) / (q * u q)) =
      ((z + q) / q) * u z * cmFrameScalar σ₁ e z t q := by
  field_simp
  <;> ring

theorem cmFrame_translate_origin (u σ₁ e : K → K) (q : K)
    (hq : q ≠ 0) (hu : u 0 = 1) (hσ : σ₁ 0 = 1)
    (he : e 0 = 1) (hs : σ₁ q ≠ 0) :
    ((0 + q) / q) * u 0 * cmFrameScalar σ₁ e 0 0 q = 1 := by
  rw [cmFrame_origin σ₁ e q hσ he hs, zero_add, div_self hq, hu, one_mul, one_mul]

end Q484.JointCrystal
