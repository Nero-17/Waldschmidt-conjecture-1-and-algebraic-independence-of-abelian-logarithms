import Q484.AddGraph.ChartGen
import Q484.Projection.ProjectiveChartRatio

namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry MvPolynomial Q484.Geometry Q484.Projection.ProjectiveChart
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra

private theorem two_ratios {K R : Type} [Field K] [CommRing R] [Algebra K R]
    (v : Fin 3 → R) (hv : v 1 = 1)
    (h : Function.Surjective (aeval (R := K) v)) :
    Function.Surjective (aeval (R := K) ![-v 0,-v 2]) := by
  intro a
  obtain ⟨p,rfl⟩ := h a
  let f : Fin 3 → MvPolynomial (Fin 2) K := ![-X 0,1,-X 1]
  have hf (i : Fin 3) : aeval ![-v 0,-v 2] (f i) = v i := by
    fin_cases i <;> simp [f,hv]
  refine ⟨aeval f p,?_⟩
  induction p using MvPolynomial.induction_on with
  | C c => rw [aeval_C, AlgHom.commutes, aeval_C]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, hf, map_mul, aeval_X]

set_option maxHeartbeats 520000 in
theorem closed_y_chart {K : Type} [Field K] (A : Over (Spec (.of K)))
    (e : A.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.hom) :
    let v := fun j : Fin 3 => e.app (U K (1 : Fin 3))
      (sectionEquiv K (1 : Fin 3) (ratio K 1 j))
    IsAffineOpen (e ⁻¹ᵁ U K (1 : Fin 3)) ∧
      Function.Surjective (aeval (R := K) ![-v 0,-v 2]) := by
  intro v
  refine ⟨(affine_U K (1 : Fin 3)).preimage e,
    two_ratios v ?_ (Q484.AddGraph.chartGen A e he 1)⟩
  unfold v
  rw [ratio_diag, map_one]
  exact map_one (e.app (U K (1 : Fin 3))).hom

#print axioms closed_y_chart
end Q484.Unnumbered
