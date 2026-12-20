import JHeightField
import Q484.HeightSilvermanGeometric

open Q484.Geometry Q484.Projection.ProjectiveChart
namespace Q484.AddChange

variable {K I : Type} [Field K] [NumberField K] [Fintype I]

/-- The absolute height of an algebraic tuple has a value independent of
the finite field chosen to represent its coordinates. -/
theorem absoluteTupleHeight_unique (x : I → AlgebraicClosure K) :
    ∃! a : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      (σ : F →ₐ[K] AlgebraicClosure K) (y : I → F),
      (∀ i, σ (y i) = x i) → affineHeight y = a := by
  obtain ⟨T, hT, u, hu⟩ := heightCoordinatesField x
  letI : NumberField T := hT
  refine ⟨affineHeight u, ?_, ?_⟩
  · intro F _ _ _ σ y hy
    exact affineHeight_common_field σ T.val y u (fun i => (hy i).trans (hu i).symm)
  · intro a ha
    exact (ha T T.val u hu).symm

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

theorem GeometricSymmetricHeight.toSilverman {A : AbelianVariety K}
    (src : GeometricSymmetricHeight A) : SilvermanGeometric A := by
  obtain ⟨n,e,closed,proj,h,C,quad,comparison⟩ := src
  refine ⟨n,e,closed,proj,h,C,quad,?_⟩
  intro z
  obtain ⟨b,hz,bound⟩ := comparison z
  obtain ⟨T, hT, y, hy⟩ := heightCoordinatesField (pivotRatios e b z hz)
  letI : NumberField T := hT
  have hb : y b = 1 := by
    apply T.val.injective
    change T.val (y b) = T.val (1 : T)
    rw [hy, pivotRatios_diag, map_one]
  refine ⟨b,hz,T,inferInstance,hT,inferInstance,T.val,y,?_,?_,bound T T.val y hy⟩
  · rw [hb]
    exact one_ne_zero
  · intro i
    rw [hb, div_one, hy]

end Q484.AddChange

