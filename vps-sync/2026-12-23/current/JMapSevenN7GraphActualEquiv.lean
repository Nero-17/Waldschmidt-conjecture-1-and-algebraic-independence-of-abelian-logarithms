import JMapSevenN7GraphFullEvaluation
import JMapSevenN7GraphPointFaithfulIsolated
import JMapSevenN7GraphReducedSections
import JMapSevenN7GraphCoordinateBridgeIsolated

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

/-- The graph tested on algebraically closed points has the actual
section ring of D. The equivalence is independent of the chosen fibre. -/
theorem n7GraphActualEquiv {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] (D : Standard A e ![i,j,r]) :
    let x := D.coord (ratios A e ![i,j,r]) ∘ n7GraphTriple
    let J := RingHom.ker (n7_chart_map (algebraMap K (n7_graph_pairs A e i j r L → L))
      (n7_graph_variables (L := L) A e i j r))
    J = RingHom.ker (MvPolynomial.aeval (R := K) x).toRingHom ∧
    ∃ E : (MvPolynomial (I ⊕ (I ⊕ I)) K ⧸ J) ≃ₐ[K] Γ(D.T.left,⊤),
      (∀ P, E (Ideal.Quotient.mk J P) = MvPolynomial.aeval x P) ∧
      ∀ y₀ : I → K, Ideal.map E.toRingEquiv.toRingHom
        (Ideal.span (Set.range (fun k => Ideal.Quotient.mk J
          (MvPolynomial.X (.inr (.inl k)) - MvPolynomial.C (y₀ k))))) =
        Ideal.span (Set.range (fun k => D.coord (ratios A e ![i,j,r]) (1,k) -
          algebraMap K Γ(D.T.left,⊤) (y₀ k))) := by
  obtain ⟨gen, finiteType, ev, coord, realize⟩ :=
    n7_graph_full_evaluation A e he i j r L D
  haveI : Algebra.FiniteType K Γ(D.T.left,⊤) := finiteType
  haveI : _root_.IsReduced Γ(D.T.left,⊤) := n7GraphReducedSections A e ![i,j,r] D
  have faithful : Function.Injective ev := n7_graph_point_faithful ev realize
  exact n7GraphCoordinateBridge A e i j r D gen ev faithful coord

#print axioms n7GraphActualEquiv
end Q484.PackSeven
