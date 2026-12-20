import Q484.CrystalFull.TransportLiftSquare
namespace Q484.CrystalFull
open Q484.Crystal
universe u
theorem torsorBasisRows23 {R A B : Type*} [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] (P : (R × R) ≃ₗ[R] A) (Q : (R × R) ≃ₗ[R] B)
    (pull : A →ₗ[R] B) (D : Matrix (Fin 2) (Fin 2) R)
    (h₀ : pull (P (1,0)) = Q (D 0 0,D 0 1))
    (h₁ : pull (P (0,1)) = Q (D 1 0,D 1 1)) :
    transportLiftMatrix P Q pull = D := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transportLiftMatrix,traceTransportRowMatrix,h₀,h₁]

theorem torsorBasis23 {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (A : WeierstrassCurve.Affine R) [A.IsElliptic]
    (A₀ : WeierstrassCurve.Affine S) [A₀.IsElliptic]
    {B : Type*} [AddCommGroup B] [Module S B]
    (refineMap : (curveCech S A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)).homology ≃ₗ[S] B)
    (pull : (curveCech S (A.map (algebraMap R S)).CoordinateRing (pdInfinityRing (A.map (algebraMap R S)))
      (pdAffineIntersection (A.map (algebraMap R S)))).homology →ₗ[S] B)
    (D : Matrix (Fin 2) (Fin 2) S)
    (h₀ : pull ((traceCurveExtension A S).map ((traceTransportBasis A).equiv (1,0))) =
      refineMap ((traceTransportBasis A₀).equiv (D 0 0,D 0 1)))
    (h₁ : pull ((traceCurveExtension A S).map ((traceTransportBasis A).equiv (0,1))) =
      refineMap ((traceTransportBasis A₀).equiv (D 1 0,D 1 1))) :
    transportLiftMatrix (traceTransportBasis (A.map (algebraMap R S))).equiv
      ((traceTransportBasis A₀).equiv.trans refineMap) pull = D := by
  simp only [trace_transport_basis_scalar,map_one,map_zero] at h₀ h₁
  exact torsorBasisRows23 _ _ _ _ h₀ h₁
#print axioms torsorBasis23
end Q484.CrystalFull
