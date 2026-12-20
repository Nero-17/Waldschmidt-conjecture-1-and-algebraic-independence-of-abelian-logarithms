import Q484.HeightFull.ActionCubicIso
import Q484.HeightFull.ActionCubicSmooth
import Q484.HeightFull.ActionCubicConnected
import Q484.HeightFull.ActionCubicGroup

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {K : Type} [Field K] {a b : K}

/-- The smooth Weierstrass cubic with its group law in its original plane model. -/
structure ActionJinModel (a b : K) where
  X : Over (Spec (.of K))
  [group : GrpObj X]
  [comm : IsCommMonObj X]
  [smooth : Smooth X.hom]
  [integral : GeometricallyIntegral X.hom]
  i : X.left ⟶ space (Fin 3) K
  [closed : IsClosedImmersion i]
  overEq : i ≫ projection (Fin 3) K = X.hom
  support : Set.range i = ↑(vectorCubicSet a b)

attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionJinModel.smooth
  ActionJinModel.integral ActionJinModel.closed

theorem actionCubicJin (jin : ActionJinModel a b) :
    ∃ (_ : GrpObj (vectorCubic a b)) (_ : IsCommMonObj (vectorCubic a b)),
      Smooth (vectorCubic a b).hom ∧ GeometricallyConnected (vectorCubic a b).hom ∧
      ∃ e : jin.X ≅ vectorCubic a b, IsMonHom e.hom ∧ IsMonHom e.inv ∧
        e.hom.left ≫ vectorCubicEmbedding a b = jin.i := by
  haveI : AlgebraicGeometry.IsReduced jin.X.left := by
    obtain ⟨h⟩ := (inferInstance : GeometricallyReduced jin.X.hom)
    exact h (𝟙 (Spec (.of K))) (𝟙 jin.X.left) jin.X.hom (IsPullback.of_horiz_isIso ⟨by simp⟩)
  haveI : GeometricallyConnected jin.X.hom := by
    constructor
    intro F _ y Z fst snd sq
    haveI : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd sq
    infer_instance
  obtain ⟨e,he⟩ := actionCubicIso a b jin.i jin.overEq jin.support
  obtain ⟨g,c,h₁,h₂⟩ := actionCubicGroup e.symm
  exact ⟨g,c,actionCubicSmooth e,actionCubicConnectedIso e,e,h₂,h₁,he⟩

#print axioms actionCubicJin
end Q484.HeightFull
