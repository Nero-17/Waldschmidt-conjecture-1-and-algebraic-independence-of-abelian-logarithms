import Q484.HeightFull.MarkedUnitKernelChoice
import Q484.HeightFull.MarkedUnitKernelBaseChange
import Q484.HeightFull.GeometricKernel
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra K ℂ]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ B) (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)
open Q484.Height Q484.Height.MarkedProjectionData
include sq in
theorem markedUnitTowerKernels
    (p : schemePoints T (Over.mk (fieldSpecMap K F)) →+ schemePoints B (Over.mk (fieldSpecMap K F)))
    (hp : ∀ y, (p y).toMul = y.toMul ≫ π)
    (pC : schemePoints T (Over.mk (fieldSpecMap K ℂ)) →+ schemePoints B (Over.mk (fieldSpecMap K ℂ)))
    (hpC : ∀ y, (pC y).toMul = y.toMul ≫ π)
    (mul : ∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
      (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc))
    (mulC : ∀ a b : Additive ℂˣ, unitPoint K ℂ Unit (fun _ => a+b) ≫ inc =
      (unitPoint K ℂ Unit (fun _ => a) ≫ inc) * (unitPoint K ℂ Unit (fun _ => b) ≫ inc)) :
    ∃ (κ : p.ker ≃+ Additive Fˣ) (κC : pC.ker ≃+ Additive ℂˣ),
      (∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc) ∧
      (∀ a, (κC.symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ inc) := by
  obtain ⟨κ,hk⟩ := hpKernelChoice π inc sq p hp (unitPoint K F Unit) unitPoint_bijective mul
  obtain ⟨κC,hi⟩ := hpKernelChoice π inc sq pC hpC (unitPoint K ℂ Unit) unitPoint_bijective mulC
  exact ⟨κ,κC,hk,hi⟩
#print axioms markedUnitTowerKernels
end Q484.HeightFull
