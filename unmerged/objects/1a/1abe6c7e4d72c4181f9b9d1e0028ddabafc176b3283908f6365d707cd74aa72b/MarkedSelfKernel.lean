import Q484.HeightComplex.MarkedSelfEquiv
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.TwistSchemeRows
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.HeightFull IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {T B : Over (Spec (.of K))}
    [GrpObj T] [IsCommMonObj T] [GrpObj B] [IsCommMonObj B]
    (π : T ⟶ B) [IsMonHom π]

noncomputable def markedSelfKernelEquiv :
    (markedGroundMap π).ker ≃+ (mapFieldPoints (L := K) π).ker where
  toFun x := ⟨markedSelfEquiv T x.val, by
    change mapFieldPoints π (restrictPoints T (fieldPointArrow K K) x.val) = 0
    rw [← markedOrbitNatural,show markedGroundMap π x.val = 0 from x.property,map_zero]⟩
  invFun x := ⟨(markedSelfEquiv T).symm x.val, by
    change markedGroundMap π _ = 0
    apply (markedSelfEquiv B).injective
    rw [map_zero,markedSelfEquiv_apply,markedOrbitNatural,← markedSelfEquiv_apply,
      AddEquiv.apply_symm_apply]
    exact x.property⟩
  left_inv x := Subtype.ext ((markedSelfEquiv T).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((markedSelfEquiv T).apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add (markedSelfEquiv T) x.val y.val)

theorem markedSelfKernel (κ₀ : (markedGroundMap π).ker ≃+ Additive Kˣ)
    (inc : schemeTorus K Unit ⟶ T)
    (hi₀ : ∀ a, (κ₀.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc) :
    ∃ κ : (mapFieldPoints (L := K) π).ker ≃+ Additive Kˣ,
      ∀ a, (κ.symm a).val.toMul = unitPoint K K Unit (fun _ => a) ≫ inc := by
  refine ⟨(markedSelfKernelEquiv π).symm.trans κ₀,fun a => ?_⟩
  change fieldPointArrow K K ≫ (κ₀.symm a).val.toMul = _
  rw [hi₀,← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  exact unitSections_change K K Unit (fun _ => a)
#print axioms markedSelfKernel
end Q484.Height
