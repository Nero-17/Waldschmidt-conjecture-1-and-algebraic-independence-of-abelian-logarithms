import Q484.HeightFull.ActionKernelGroup
import Q484.HeightFull.MarkedUnitKernelChoice
import Q484.HeightComplex.MarkedSelfKernel
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {T B : Over (Spec (.of K))}
    [GrpObj T] [IsCommMonObj T] [GrpObj B] [IsCommMonObj B]
    (π : T ⟶ B) [IsMonHom π]
    (rigid : schemeTorus K Unit ≅ pullback π (1 : Over.mk (𝟙 _) ⟶ B))

theorem actionKernelSections (law : actionKernelLaw π rigid) (a b : Additive Kˣ) :
    let inc := actionKernelIncl π rigid
    unitSections K Unit (fun _ => a+b) ≫ inc =
      (unitSections K Unit (fun _ => a) ≫ inc) * (unitSections K Unit (fun _ => b) ≫ inc) := by
  let inc := actionKernelIncl π rigid
  have h (z : Additive Kˣ) : fieldPointArrow K K ≫ unitSections K Unit (fun _ => z) =
      unitPoint K K Unit (fun _ => z) := by
    apply Over.OverMorphism.ext
    exact unitSections_change K K Unit (fun _ => z)
  apply Additive.ofMul.injective
  apply (markedSelfEquiv T).injective
  apply Additive.toMul.injective
  change fieldPointArrow K K ≫ unitSections K Unit (fun _ => a+b) ≫ inc =
    fieldPointArrow K K ≫ ((unitSections K Unit (fun _ => a) ≫ inc) *
      (unitSections K Unit (fun _ => b) ≫ inc))
  rw [MonObj.comp_mul,← Category.assoc,← Category.assoc,← Category.assoc,h,h,h]
  exact actionKernel_mul π rigid law a b

theorem actionCommonKernel (F : Type) [Field F] [Algebra K F] [Algebra K ℂ]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from actionKernelIncl π rigid)]
    (comult : actionKernelComult K) :
    let inc := actionKernelIncl π rigid
    actionKernelLaw π rigid ∧ IsPullback inc (lineBase _) π 1 ∧
    (∀ a b : Additive Kˣ, unitSections K Unit (fun _ => a+b) ≫ inc =
      (unitSections K Unit (fun _ => a) ≫ inc) * (unitSections K Unit (fun _ => b) ≫ inc)) ∧
    (∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
      (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc)) ∧
    (∀ a b : Additive ℂˣ, unitPoint K ℂ Unit (fun _ => a+b) ≫ inc =
      (unitPoint K ℂ Unit (fun _ => a) ≫ inc) * (unitPoint K ℂ Unit (fun _ => b) ≫ inc)) ∧
    ∃ κK : (markedGroundMap π).ker ≃+ Additive Kˣ,
      ∀ a, (κK.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc := by
  have law := actionKernelLaw_of_group π rigid comult
  have sq := actionKernel_pullback π rigid
  have mulK := actionKernelSections π rigid law
  exact ⟨law,sq,mulK,actionKernel_mul π rigid law,actionKernel_mul π rigid law,
    MarkedProjectionData.hpKernelChoice π (actionKernelIncl π rigid) sq
      (markedGroundMap π) (fun _ => rfl) (unitSections K Unit)
      (unitSections K Unit).bijective mulK⟩

#print axioms actionKernelSections
#print axioms actionCommonKernel
end Q484.Height
