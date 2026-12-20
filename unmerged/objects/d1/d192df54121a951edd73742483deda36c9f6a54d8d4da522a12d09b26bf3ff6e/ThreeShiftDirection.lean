import Q484.MixedSlots.ThreeShiftLocal
namespace Q484.MixedSlots
open Q484.JointCrystal Q484.FourierCut Matrix
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)
  (e : Fin 6 ≃ Fin 3 × Fin 2) (P : Fin 3 → Mat2 ℂ)

def threeShiftOmega : Matrix (Fin 6) (Fin 6) ℂ :=
  (threeShiftColumn P).submatrix e e

def threeShiftTangent : Matrix (Fin 6) (Fin 6) ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) • (threeShiftOmega e P)⁻¹

theorem threeShiftOmegaUnit (hP : ∀ i, (P i).det ≠ 0) : IsUnit (threeShiftOmega e P) := by
  have h₁ : (fun i => P i * (P i)⁻¹) = (fun _ => (1 : Mat2 ℂ)) :=
    funext fun i => Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hP i))
  have h₂ : (fun i => (P i)⁻¹ * P i) = (fun _ => (1 : Mat2 ℂ)) :=
    funext fun i => Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hP i))
  refine ⟨⟨threeShiftOmega e P,threeShiftOmega e (fun i => (P i)⁻¹),?_,?_⟩,rfl⟩
  · unfold threeShiftOmega
    rw [Matrix.submatrix_mul_equiv,← threeShiftColumn_mul,h₁,threeShiftColumn_one,
      Matrix.submatrix_one_equiv]
  · unfold threeShiftOmega
    rw [Matrix.submatrix_mul_equiv,← threeShiftColumn_mul,h₂,threeShiftColumn_one,
      Matrix.submatrix_one_equiv]

theorem threeShiftComplex_vec (B : Fin 3 → Mat2 ℂ) (x : Fin 6 → ℂ)
    (i : Fin 3) (j : Fin 2) :
    ((threeShiftColumn B).submatrix e e).mulVec x (e.symm (i,j)) =
      (B i).mulVec (fun k => x (e.symm (i,k))) j := by
  simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply,Equiv.apply_symm_apply]
  have hh (l : Fin 3 × Fin 2) : threeShiftColumn B (i,j) l =
      ∑ k : Fin 2, if l = (i,k) then B i j k else 0 := by
    rcases l with ⟨r,u⟩
    by_cases hr : i = r
    · subst r
      simp [threeShiftColumn]
    · simp [threeShiftColumn,hr,Ne.symm hr]
  have hs := Equiv.sum_comp e (fun l => threeShiftColumn B (i,j) l * x (e.symm l))
  simp only [Equiv.symm_apply_apply] at hs
  rw [hs]
  simp only [hh,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

variable (hp : ∀ i, P i 0 0 = (d i).Λ (1,0) ∧ P i 0 1 = (d i).Λ (0,1))
  (hΩ : IsUnit (threeShiftOmega e P)) (B : Matrix (Fin 6) (Fin 6) ℂ)

include hp hΩ in
theorem threeShiftDirection (i : Fin 3) (j : Fin 6) :
    threeShiftArgument d e i (symbolDirections (threeShiftTangent e P * B)ᵀ j) =
      B (e.symm (i,0)) j := by
  have hτ : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hx : symbolDirections (threeShiftTangent e P * B)ᵀ j =
      fun k => ((threeShiftOmega e P)⁻¹ * B) k j := by
    funext k
    rw [symbolDirections,transpose_apply,threeShiftTangent,Matrix.smul_mul,Matrix.smul_apply,
      smul_eq_mul,mul_div_cancel_left₀ _ hτ]
  rw [hx]
  let x := fun k => ((threeShiftOmega e P)⁻¹ * B) k j
  have he : (threeShiftOmega e P).mulVec x (e.symm (i,0)) = B (e.symm (i,0)) j := by
    change (threeShiftOmega e P * ((threeShiftOmega e P)⁻¹ * B)) (e.symm (i,0)) j = _
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hΩ),
      Matrix.one_mul]
  rw [← he]
  refine Eq.trans ?_ (threeShiftComplex_vec e P x i 0).symm
  change x (e.symm (i,0)) * (d i).Λ (1,0) + x (e.symm (i,1)) * (d i).Λ (0,1) = _
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_two,(hp i).1,(hp i).2]
  ring

include hp hΩ in
theorem threeShiftDirectionSum (i : Fin 3) (z : Fin 6 → ℂ) :
    threeShiftArgument d e i (∑ j, z j • symbolDirections (threeShiftTangent e P * B)ᵀ j) =
      ∑ j, z j * B (e.symm (i,0)) j := by
  simp only [map_sum,map_smul,threeShiftDirection d e P hp hΩ B i,smul_eq_mul]

#print axioms threeShiftOmegaUnit
#print axioms threeShiftDirectionSum
end
end Q484.MixedSlots
