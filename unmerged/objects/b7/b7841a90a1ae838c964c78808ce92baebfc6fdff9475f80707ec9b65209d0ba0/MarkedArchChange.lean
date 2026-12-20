import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightComplex.VectorOrbitActual
import Q484.AddChange.BaseChange

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {L F I : Type} [Field L] [Field F] [Algebra L F] [Algebra L ℂ]
    {A : AbelianVariety L}

theorem markedArchIncl (B : Over (Spec (.of L))) [GrpObj B] [IsCommMonObj B]
    (τ : F →ₐ[L] ℂ) (x : schemePoints B (fieldSource L)) :
    restrictPoints B (changeArrow τ) (restrictPoints B (fieldPointArrow L F) x) =
      restrictPoints B (fieldPointArrow L ℂ) x := by
  have hc : changeArrow τ ≫ fieldPointArrow L F = fieldPointArrow L ℂ := by
    apply Over.OverMorphism.ext
    exact Over.w (changeArrow τ)
  apply Additive.toMul.injective
  change changeArrow τ ≫ fieldPointArrow L F ≫ x.toMul =
    fieldPointArrow L ℂ ≫ x.toMul
  rw [← Category.assoc,hc]

theorem markedArchChange (E : VectorExtension A)
    {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
    (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
    {R : I → E.points} (Rstar : schemePoints G (fieldSource L))
    (hR : ∀ i, markedGroundMap (liftV i) Rstar = R i)
    (τ : F →ₐ[L] ℂ) (i : I) :
    gridVectorHom E liftV (restrictPoints E.total (changeArrow τ)) i
      (restrictPoints G (fieldPointArrow L F) Rstar) =
      restrictPoints E.total (fieldPointArrow L ℂ) (R i) := by
  rw [gridVectorHom,AddMonoidHom.comp_apply,← markedOrbitNatural F (liftV i) Rstar,hR]
  exact markedArchIncl E.total τ (R i)

#print axioms markedArchIncl
#print axioms markedArchChange
end Q484.HeightFull
