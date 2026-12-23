import JMapSevenN7GraphPointFaithfulIsolated
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5400000

theorem n7_graph_full_evaluation {K I : Type} [Field K] [Fintype I]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom) (i j r : I)
    (L : Type) [Field L] [Algebra K L] (D : Standard A e ![i,j,r]) :
    Function.Surjective (MvPolynomial.aeval (R := K) (D.coord (ratios A e ![i,j,r]))) ∧
    Algebra.FiniteType K Γ(D.T.left,⊤) ∧
    ∃ ev : Γ(D.T.left,⊤) →ₐ[K] (n7_graph_pairs A e i j r L → L),
      (∀ P k, ev (D.coord (ratios A e ![i,j,r]) (0,k)) P =
        n7_graph_variables A e i j r (.inl k) P ∧
      ev (D.coord (ratios A e ![i,j,r]) (1,k)) P =
        n7_graph_variables A e i j r (.inr (.inl k)) P ∧
      ev (D.coord (ratios A e ![i,j,r]) (2,k)) P =
        n7_graph_variables A e i j r (.inr (.inr k)) P) ∧
      ∀ φ : Γ(D.T.left,⊤) →ₐ[K] L, ∃ P : n7_graph_pairs A e i j r L,
        ∀ b, ev b P = φ b := by
  have gen := standard_gen A e ![i,j,r] he D
  obtain ⟨ev,coord⟩ := n7_graph_ev_exists A e i j r L D
  refine ⟨gen,Algebra.FiniteType.of_surjective _ gen,ev,coord,?_⟩
  intro φ
  obtain ⟨P,hP⟩ := n7_graph_coord_realize A e i j r L D φ
  refine ⟨P,?_⟩
  let ψ : Γ(D.T.left,⊤) →ₐ[K] L := (Pi.evalAlgHom K (fun _ => L) P).comp ev
  have agree : ψ.comp (MvPolynomial.aeval (R := K) (D.coord (ratios A e ![i,j,r]))) =
      φ.comp (MvPolynomial.aeval (R := K) (D.coord (ratios A e ![i,j,r]))) := by
    apply MvPolynomial.algHom_ext
    rintro ⟨s,k⟩
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    fin_cases s
    · exact (coord P k).1.trans (hP k).1.symm
    · exact (coord P k).2.1.trans (hP k).2.1.symm
    · exact (coord P k).2.2.trans (hP k).2.2.symm
  intro b
  obtain ⟨f,rfl⟩ := gen b
  exact DFunLike.congr_fun agree f

#print axioms n7_graph_full_evaluation
end Q484.PackSeven
