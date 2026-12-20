import Q484.HeightFull.ReceiveChart
import Q484.HeightFull.ReceiveSignedSite

namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout MvPolynomial
noncomputable section
variable {I J V X F : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)

theorem signedContraction
    (φ : MvPolynomial (MarkParam I J) F →+* ℂ)
    (D : MvPolynomial (MarkParam I J) F)
    (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (model : ℂ) {δ : ℝ} (h : ‖φ D - model‖ ≤ δ) :
    let M := absorbScalar r model (fun w => φ (T w))
    model = ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w ∧
    (∀ w, w ≠ (fun _ => .scalar) → M w = φ (T w)) ∧
    ∀ y : Word I J r → ℂ,
      ‖(∑ w, φ (chartWords r id D T w) * y w) - ∑ w, M w * y w‖ ≤
        δ * ‖y (fun _ => .scalar)‖ := by
  intro M
  refine ⟨absorbScalar_eq r _ _,fun w hw => by simp [M,absorbScalar,hw],?_⟩
  intro y
  have em : (∑ w, M w * y w) = (∑ w, φ (T w) * y w) +
      (model - ∑ w, φ (T w) * pureCoordinates (2*r) (direction I J ℂ) w) *
        y (fun _ => .scalar) := by
    simp only [M,absorbScalar,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [chartWords_arch_eq,em,MvPolynomial.rename_id,add_sub_add_left_eq_sub,
    ← sub_mul,sub_sub_sub_cancel_right,norm_mul]
  exact mul_le_mul_of_nonneg_right h (norm_nonneg _)

end
end Q484.HeightGrid
