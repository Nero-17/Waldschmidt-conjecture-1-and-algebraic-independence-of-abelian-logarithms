import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedUnitKernelChoice
namespace Q484.HeightComplex
open Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open Q484.Height Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ B) [IsMonHom π] (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)
include sq in
theorem markedGroundKernel
    (mul₀ : ∀ a b : Additive Kˣ, unitSections K Unit (fun _ => a+b) ≫ inc =
      (unitSections K Unit (fun _ => a) ≫ inc) * (unitSections K Unit (fun _ => b) ≫ inc)) :
    ∃ κK : (markedGroundMap π).ker ≃+ Additive Kˣ,
      ∀ a, (κK.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc :=
  hpKernelChoice π inc sq (markedGroundMap π) (fun _ => rfl)
    (unitSections K Unit) (unitSections K Unit).bijective mul₀
#print axioms markedGroundKernel
end Q484.HeightComplex
