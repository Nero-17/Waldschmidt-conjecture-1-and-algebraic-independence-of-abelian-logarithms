import Q484.SignedOrders.Marking
import Q484.Signed.CrystalTranspose

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Signed Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
  {G N : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup N] [Module K N]

theorem SignedMarking.independent_transpose [IsAlgClosed K]
    (s : Basis (Fin 2) K N) (v v' : N →ₗ[K] N)
    (Q : G →ₗ[ℚ] K) (R : G →ₗ[ℚ] G →ₗ[ℚ] K) (hs : ∀ x y, R x y = R y x)
    (P : Basis I ℚ G) (p : ℕ) (hp : p.Prime)
    (htr : LinearMap.toMatrix s s v' = (LinearMap.toMatrix s s v).transpose)
    (data : SignedMarking F s v' Q R P) :
    AlgebraicIndependent (matrixField F (LinearMap.toMatrix s s ((p : K)⁻¹ • v)))
      (directionEntries Q R hs P) := by
  have h := SignedMarking.independent s v' Q R hs P p hp data
  have eq : LinearMap.toMatrix s s ((p : K)⁻¹ • v') =
      (LinearMap.toMatrix s s ((p : K)⁻¹ • v)).transpose := by
    rw [map_smul, map_smul, htr, Matrix.transpose_smul]
  rw [eq,matrixField_transpose] at h
  exact h

#print axioms SignedMarking.independent_transpose
end Q484.JointCrystal

