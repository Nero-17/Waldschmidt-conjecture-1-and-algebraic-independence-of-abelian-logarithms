import Q484.Crystal.ExceptionNeroFirstManyPhysical
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency true

def firstQuotientArrow {D : Type} [Ring D] (d j : D) : Fin 4 → D :=
  ![-4+3*j, 1, -4-3*j, -13+3*(d*j)]

def firstQuotientScale : Fin 4 → ℕ := ![5,1,5,14]

theorem firstQuotientAction {L K D : Type} [Field L] [CharZero L] [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] (ρ : D →ₐ[ℚ] Frame K) (d j : D)
    (σ : L →+* K) (w : L) (a : K) (ha : a ≠ 0)
    (hD : ρ d = !![σ w,0;0,-σ w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (i : Fin 4) :
    let M := neroModeMatrix (neroConcreteNormalize (neroConcreteP w))
      (neroConcreteNormalize (neroConcreteQ w))
    ρ (firstQuotientArrow d j i) = (firstQuotientScale i : K) •
      (!![a,0;0,a⁻¹] * (M i).map σ * !![a⁻¹,0;0,a]) := by
  intro M
  fin_cases i <;>
    norm_num [firstQuotientArrow,firstQuotientScale,map_add,map_sub,map_mul,map_ofNat,hD,hJ]
  all_goals
    ext r s
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply,
      Matrix.ofNat_apply, map_ofNat]
    fin_cases r <;> fin_cases s <;>
      norm_num [M, neroModeMatrix, neroConcreteNormalize, neroConcreteP, neroConcreteQ,
        Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        Matrix.ofNat_apply, Matrix.smul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply, map_ofNat, map_natCast] <;> field_simp <;> ring

#print axioms firstQuotientAction
end Q484.Crystal.NeroFirstCopy
