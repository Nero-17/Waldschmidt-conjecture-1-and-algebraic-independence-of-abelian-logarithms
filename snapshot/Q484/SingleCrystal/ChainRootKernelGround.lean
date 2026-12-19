import Q484.SingleCrystal.ChainRootPureKernel
import Q484.Height.SchemeFibre
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed Q484.Height Q484.Crystal
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I K : Type} [LinearOrder I] [Fintype I] [Field K]
  {B : Over (Spec (.of K))} [GrpObj B] [IsCommMonObj B]
  {H : PairIndex I → Over (Spec (.of K))}
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)]
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]

theorem chainRootKernelGround
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
    (f : ∀ j, H j ⟶ B) [∀ j, IsMonHom (f j)]
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a) :
    ∃ κ₀ : ∀ j, (mapFieldPoints (L:=K) (f j)).ker ≃+ Additive Kˣ,
      (∀ j a, ((κ₀ j).symm a).val = curveTorusInjection K mul (inc j) a) ∧
      ∀ (F : Type) [Field F] [Algebra K F]
        (κ : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ),
        (∀ j a, ((κ j).symm a).val = curveTorusInjection F mul (inc j) a) →
        ∀ j v, towerPoints K K F (H j) ((κ₀ j).symm (Additive.ofMul v)).val =
          ((κ j).symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom v))).val := by
  choose κ₀ h₀ using fun j => chainRootPureKernel (F:=K) mul (inc j) (f j) (zero j) (ex j)
  refine ⟨κ₀,h₀,?_⟩
  intro F _ _ κ hk j v
  rw [h₀,hk]
  change towerPoints K K F (H j) (mapFieldPoints (inc j) (curveFieldEquiv mul K (Additive.ofMul v))) =
    mapFieldPoints (inc j) (curveFieldEquiv mul F (curveUnitsHom (algebraMap K F) (Additive.ofMul v)))
  rw [← curveFieldEquiv_nat mul F K (Additive.ofMul v)]
  exact congrArg Additive.ofMul (Category.assoc (towerArrow K K F)
    (curveFieldEquiv mul K (Additive.ofMul v)).toMul (inc j)).symm

#print axioms chainRootKernelGround
end Q484.JointCrystal
