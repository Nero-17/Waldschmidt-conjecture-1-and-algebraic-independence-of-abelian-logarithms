import Q484.AddGraph.Normalized
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddGraph
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
variable {K I : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (a : Fin 3 → I)

theorem n7GraphSchemeChart (he : e ≫ projection I K = A.variety.hom)
    (W : Standard A e a) :
    ∃ D : Standard A e a, IsAffine D.T.left ∧
      Function.Surjective (MvPolynomial.aeval (R := K) (D.coord (ratios A e a))) ∧
      (∃ u : D.T ≅ W.T, u.hom ≫ W.m = D.m ∧ u.inv ≫ D.m = W.m) ∧
      ∀ (L : Type) [NormedField L] [Algebra K L]
        (y : Fin 3 → (Over.mk (fieldSpecMap K L) ⟶ A.variety)) (x : Fin 3 → I → L),
        (∀ r, Normalized ((y r).left ≫ e) (x r)) → (∀ r, x r (a r) = 1) →
        y 0 * y 1 = y 2 →
        ∃ g : Over.mk (fieldSpecMap K L) ⟶ D.T,
          (∀ r, g ≫ D.p r ≫ chartMap A e a r = y r) ∧
          ∀ r j, ambientEval ⊤ g trivial (D.coord (ratios A e a) (r,j)) = x r j := by
  obtain ⟨D⟩ := standard_exists A e a
  refine ⟨D,D.affine,standard_gen A e a he D,?_,?_⟩
  · obtain ⟨u,hu⟩ := W.lift D.T D.m D.eqn
    obtain ⟨v,hv⟩ := D.lift W.T W.m W.eqn
    have huv : u ≫ v = 𝟙 D.T := by
      apply Over.OverMorphism.ext
      apply (cancel_mono D.m.left).mp
      have h : (u ≫ v) ≫ D.m = 𝟙 D.T ≫ D.m := by rw [Category.assoc,hv,hu,Category.id_comp]
      exact congrArg (fun z => z.left) h
    have hvu : v ≫ u = 𝟙 W.T := by
      apply Over.OverMorphism.ext
      apply (cancel_mono W.m.left).mp
      have h : (v ≫ u) ≫ W.m = 𝟙 W.T ≫ W.m := by rw [Category.assoc,hu,hv,Category.id_comp]
      exact congrArg (fun z => z.left) h
    exact ⟨⟨u,v,huv,hvu⟩,hu,hv⟩
  · intro L norm alg y x hx ha hadd
    exact standard_normalized A e a D y x hx ha hadd
end Q484.PackSeven
