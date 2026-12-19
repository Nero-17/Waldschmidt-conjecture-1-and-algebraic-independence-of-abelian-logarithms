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
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]

theorem chainRootPureKernel
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ A) [IsMonHom i]
    [Mono i] (f : A ⟶ B) [IsMonHom f] (zero : i ≫ f = 1)
    (ex : ∀ U (a : U ⟶ A), a ≫ f = 1 → ∃ b, b ≫ i = a) :
    ∃ κ : (mapFieldPoints (L:=F) f).ker ≃+ Additive Fˣ,
      ∀ a, (κ.symm a).val = curveTorusInjection F mul i a := by
  have h (y : fieldRows A F) : mapFieldPoints f y = 0 ↔ ∃ z, curveTorusInjection F mul i z = y :=
    curve_torus_exact mul i f zero ex (AddEquiv.refl (fieldRows B F)) y
  let d := (curveTorusInjection F mul i).codRestrict (mapFieldPoints (L:=F) f).ker
    (fun a => AddMonoidHom.mem_ker.mpr ((h _).mpr ⟨a,rfl⟩))
  have bij : Function.Bijective d := by
    refine ⟨fun x y e => curve_torus_injective mul i (congrArg Subtype.val e),?_⟩
    intro y
    obtain ⟨a,ha⟩ := (h y.val).mp y.property
    exact ⟨a,Subtype.ext ha⟩
  exact ⟨(AddEquiv.ofBijective d bij).symm,fun _ => rfl⟩
#print axioms chainRootPureKernel
end Q484.JointCrystal
