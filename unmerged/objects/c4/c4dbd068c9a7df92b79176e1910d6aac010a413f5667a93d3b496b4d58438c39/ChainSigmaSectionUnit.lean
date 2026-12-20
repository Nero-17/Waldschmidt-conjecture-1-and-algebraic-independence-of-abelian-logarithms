import Q484.HeightFull.TorusChange
import Q484.JointCrystal.CurveTorusInjection
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  [Algebra F L] [IsScalarTower K F L]
  {G A B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
  [GrpObj B] [IsCommMonObj B]


open Q484.Height.IntegralTorus
theorem chainSigmaSectionUnit [GrpObj (Q484.Mixed.schemeTorus K Unit)] [IsCommMonObj (Q484.Mixed.schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (i : Q484.Mixed.schemeTorus K Unit ⟶ A) [IsMonHom i]
    (f : A ⟶ B) [IsMonHom f]
    (κ : (mapFieldPoints (L:=F) f).ker ≃+ Additive Fˣ)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ i) :
    ∀ t, (κ.symm t).val = curveTorusInjection F mul i t := by
  intro t
  apply Additive.toMul.injective
  rw [hi]
  rfl
#print axioms chainSigmaSectionUnit
end Q484.JointCrystal
