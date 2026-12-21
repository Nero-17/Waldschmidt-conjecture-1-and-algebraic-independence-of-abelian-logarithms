import Mathlib
namespace Q484.JointCrystal
variable {F : Type*} [Field F]
theorem cm_rigidify (z q s e : F) (σ : F → F)
    (hz : z ≠ 0) (hq : q ≠ 0) (hzq : z + q ≠ 0)
    (hs : s ≠ 0) (hσz : σ z ≠ 0) (hσq : σ q ≠ 0) :
    (q / s) * (z / (z + q)) *
      ((s / q) * ((z + q) / z) * (σ (z + q) / (σ z * σ q)) * e) =
      σ (z + q) / (σ z * σ q) * e := by
  field_simp <;> ring

theorem cm_rigidify_zero (q e : F) (σ : F → F)
    (hσ : σ 0 = 1) (hσq : σ q ≠ 0) (he : e = 1) :
    σ (0 + q) / (σ 0 * σ q) * e = 1 := by
  rw [zero_add, hσ, one_mul, he, mul_one, div_self hσq]

theorem cm_sigma_unit (σ : F → F) (z q e : F)
    (hz : σ z ≠ 0) (hq : σ q ≠ 0) (hs : σ (z + q) ≠ 0) (he : e ≠ 0) :
    ∃ u : Fˣ, (u : F) = σ (z + q) / (σ z * σ q) * e :=
  ⟨Units.mk0 _ (mul_ne_zero (div_ne_zero hs (mul_ne_zero hz hq)) he), rfl⟩
end Q484.JointCrystal
