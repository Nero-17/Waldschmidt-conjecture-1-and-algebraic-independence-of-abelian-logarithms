import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap

namespace Q484.JointCrystal
open WeierstrassCurve MvPolynomial
set_option maxHeartbeats 3500000
variable {K : Type} [Field K] (W : WeierstrassCurve.Affine K) (F : Type) [Field F] [Algebra K F]

theorem chainAddSubMapBase (i : Fin 3) :
    addSubMap (W.baseChange F) i = MvPolynomial.map (algebraMap K F) (addSubMap W i) := by
  fin_cases i <;> simp [addSubMap, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

theorem chainAddSubCoeffBase [W.IsElliptic] (ij : Fin 3 × Fin 3) :
    C (↑(W.map (algebraMap K F)).Δ'⁻¹ : F) * addSubMapCoeff (W.baseChange F) ij =
      MvPolynomial.map (algebraMap K F) (C (↑W.Δ'⁻¹ : K) * addSubMapCoeff W ij) := by
  rw [map_mul, MvPolynomial.map_C]
  congr 1
  · exact congrArg C (W.coe_inv_map_Δ' (algebraMap K F))
  · rcases ij with ⟨i,j⟩
    fin_cases i <;> fin_cases j <;>
      simp [addSubMapCoeff, WeierstrassCurve.baseChange, map_b₂, map_b₄, map_b₆, map_b₈, map_ofNat]

#print axioms chainAddSubMapBase
#print axioms chainAddSubCoeffBase
end Q484.JointCrystal
