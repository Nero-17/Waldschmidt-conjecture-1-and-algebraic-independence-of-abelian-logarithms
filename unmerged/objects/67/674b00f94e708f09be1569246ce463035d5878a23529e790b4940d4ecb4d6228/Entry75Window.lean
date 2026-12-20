import Q484.JointCrystal.CurveConclusion
import Q484.Crystal.TraceDet
namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout MvPolynomial
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
local notation "J" => PairIndex I

theorem entry75Window [IsAlgClosed K] (a : ℤ) (ha : a ≠ 0)
    (l : I → Fin 2 → K) (g : J → K)
    (A : Matrix (Fin 2) (Fin 2) F) (L T : Matrix (Fin 2) (Fin 2) K) (hl : L.det = 1)
    (inter : T * L = L * A.map (algebraMap F K))
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hd : D.det = 1)
    (data : CurveFullWindowInput e₀ (scaledMarks (a : K) l g) L⁻¹ U (rawFrame U D m)) :
    KatzOrbit F T ∧ AlgebraicIndependent (IntermediateField.adjoin F
      (Set.range (fun ij : Fin 2 × Fin 2 => T ij.1 ij.2))) (originalMarks l g) := by
  have hb : L⁻¹.det = 1 := by rw [Matrix.det_nonsing_inv, hl, Ring.inverse_one]
  have hL : IsUnit L.det := by rw [hl]; exact isUnit_one
  have ht : T = (L⁻¹)⁻¹ * A.map (algebraMap F K) * L⁻¹ := by
    rw [Matrix.nonsing_inv_nonsing_inv L hL, ← inter, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv L hL, mul_one]
  exact (curve_conclusion a ha l g A L⁻¹ T hb ht hsep e₀ U D m hu hd data).2

#print axioms entry75Window
end Q484.JointCrystal

