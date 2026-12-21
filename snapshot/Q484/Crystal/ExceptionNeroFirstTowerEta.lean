import Q484.Crystal.ExceptionNeroFirstPeriodTower
import Q484.MixedSlots.FirstPeriodEtaWp
open scoped PeriodPair

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}
    {E : VectorExtension A} {e : A.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject A e i ⟶ E.total} [Algebra L ℂ] {c g₂ : L}

theorem firstTowerEta (data : MarkedArchClassical E e s c g₂)
    {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F] [Algebra F ℂ]
    {W : Fin 3 → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (W i) F)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (i : Fin 3)
    (hl : data.Λ = (d i).Λ)
    (hd : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z)
    (hx : ∀ z, data.S z ≠ 0 → data.X z = ℘[threeShiftPair d hi i] z) :
    ∃ q : ℤ × ℤ →+ ℂ, q = data.quasi ∧
      q (1,0) = threeShiftPeriods d hi i 1 0 ∧ q (0,1) = threeShiftPeriods d hi i 1 1 ∧
      (∀ v, data.expV ((d i).Λ v,q v) = 0) ∧
      (∀ z t, data.expV (z,t) = 0 ↔ ∃ v, (d i).Λ v = z ∧ q v = t) := by
  obtain ⟨q,hq,h₀,h₁⟩ := firstPeriodEtaWp data d hi i hl hd hx
  refine ⟨q,hq,h₀,h₁,?_,?_⟩
  · intro v
    rw [← hl,hq]
    exact data.periodV v
  · intro z t
    rw [← hl,hq]
    exact firstTowerKernel data z t

#print axioms firstTowerEta
end Q484.Crystal.NeroFirstCopy
