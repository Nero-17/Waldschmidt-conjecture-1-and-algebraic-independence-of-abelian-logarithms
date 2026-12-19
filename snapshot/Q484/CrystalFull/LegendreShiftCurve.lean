import Q484.Crystal.Legendre

namespace Q484.Crystal
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K] [CharZero K]
set_option maxHeartbeats 1200000

def legendreShiftR (t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1,0;(1-2*t)/3,1]

def legendreShiftRInv (t : K) : Matrix (Fin 2) (Fin 2) K :=
  !![1,0;-((1-2*t)/3),1]

def legendreShiftF (t₀ t : K) (B : Matrix (Fin 2) (Fin 2) K) :=
  legendreShiftR t * B⁻¹ * legendreShiftRInv t₀

theorem legendreShiftR_mul_inv (t : K) : legendreShiftR t * legendreShiftRInv t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [legendreShiftR,legendreShiftRInv,Matrix.mul_apply,Fin.sum_univ_two]

theorem legendreShiftR_inv_mul (t : K) : legendreShiftRInv t * legendreShiftR t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [legendreShiftR,legendreShiftRInv,Matrix.mul_apply,Fin.sum_univ_two]

theorem legendreShiftF_transport (t₀ t : K) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : IsUnit B.det) : legendreShiftF t₀ t B * legendreShiftR t₀ * B = legendreShiftR t := by
  rw [legendreShiftF,mul_assoc _ (legendreShiftRInv t₀),legendreShiftR_inv_mul,mul_one,
    mul_assoc,Matrix.nonsing_inv_mul B hB,mul_one]

theorem legendreShiftF_basis (t₀ t : K) (B : Matrix (Fin 2) (Fin 2) K) (e : K)
    (hB : IsUnit B.det) :
    legendreShiftF t₀ t B * !![1,0;e,1] =
      legendreShiftR t * B⁻¹ * legendreShiftRInv t₀ * !![1,0;e,1] :=
  legendre_change_basis _ _ _ _ _ _ e (legendreShiftR_mul_inv t₀)
    (Matrix.mul_nonsing_inv B hB) (legendreShiftF_transport t₀ t B hB)

theorem legendreShift_basis (t x w : K) :
    legendreShiftR t *ᵥ ![w,(x-(1+t)/3)*w] = ![w,(x-t)*w] := by
  ext i
  fin_cases i <;> simp [legendreShiftR,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;> ring

theorem legendreShift_curve (t x : K) :
    x * (x-1) * (x-t) = (x-(1+t)/3)^3 +
      (t-(1+t)^2/3)*(x-(1+t)/3) + (t*(1+t)/3-2*(1+t)^3/27) := by ring

#print axioms legendreShiftF_transport
#print axioms legendreShiftF_basis
#print axioms legendreShift_basis
#print axioms legendreShift_curve
end
end Q484.Crystal
