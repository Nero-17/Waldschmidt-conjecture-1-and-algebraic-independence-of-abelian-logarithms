import Q484.MixedSlots.FirstPeriodEta

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.Crystal Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

theorem pairCMRefN6 (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (W i) F)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (i : Fin 3)
    (hl : data.Λ = (d i).Λ)
    (hz : ∀ z, (d i).exp z ≠ 0 → data.ζ z = tracePeriodZeta (threeShiftPair d hi i) z) :
    !![data.Λ (1,0),data.Λ (0,1);data.quasi (1,0),data.quasi (0,1)] =
      threeShiftPeriods d hi i := by
  obtain ⟨η,he,h₀,h₁⟩ := firstPeriodEta data d hi i hl hz
  rw [he] at h₀ h₁
  rw [hl,h₀,h₁]
  rfl

#print axioms pairCMRefN6
end Q484.Crystal.NeroFirstCopy
