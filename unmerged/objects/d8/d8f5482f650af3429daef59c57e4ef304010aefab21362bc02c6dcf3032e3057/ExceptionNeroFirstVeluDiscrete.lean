import Q484.Crystal.ExceptionNeroFirstPeriodTower
namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)

open Filter Topology

theorem firstVeluDiscrete :
    ∀ᶠ y in 𝓝 (0 : ℂ × ℂ), data.expV y = 0 → y = 0 := by
  have hs : Tendsto (fun z => data.S z / z) (𝓝[≠] 0) (𝓝 1) := by
    apply (hasDerivAt_iff_tendsto_slope.mp data.disc.one).congr'
    exact Eventually.of_forall fun z => by simp [slope_def_field,data.disc.zero]
  have nz : ∀ᶠ z in 𝓝[≠] (0 : ℂ), data.S z ≠ 0 := by
    filter_upwards [hs.eventually_ne one_ne_zero] with z hz
    exact fun h => hz (by simp [h])
  have near : ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → data.S z ≠ 0 :=
    eventually_nhdsWithin_iff.mp nz
  have tend : Tendsto Prod.fst (𝓝 (0 : ℂ × ℂ)) (𝓝 (0 : ℂ)) :=
    continuous_fst.continuousAt
  filter_upwards [tend.eventually near] with y hy
  intro h
  have h₁ : y.1 = 0 := by
    by_contra ne
    exact hy ne ((data.hz _).mpr (data.proj y.1 y.2 h))
  refine Prod.ext h₁ (data.vertical y.2 ?_)
  rw [← h₁]
  exact h

#print axioms firstVeluDiscrete
end Q484.Crystal.NeroFirstCopy
