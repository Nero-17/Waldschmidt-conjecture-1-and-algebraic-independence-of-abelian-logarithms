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

theorem chainSigmaSectionKernel
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ A) [IsMonHom i]
    (f : A ⟶ B) [IsMonHom f]
    (κ : (mapFieldPoints (L:=F) f).ker ≃+ Additive Fˣ)
    (hk : ∀ t, (κ.symm t).val = curveTorusInjection F mul i t)
    (k : (mapFieldPoints (L:=L) f).ker ≃+ Additive Lˣ)
    (hl : ∀ t, (k.symm t).val = curveTorusInjection L mul i t) (a : Fˣ) :
    towerPoints K F L A (κ.symm (Additive.ofMul a)).val =
      (k.symm (Additive.ofMul (Units.map (algebraMap F L).toMonoidHom a))).val := by
  rw [hk,hl]
  let t : Additive Fˣ := Additive.ofMul a
  symm
  change mapFieldPoints i (curveFieldEquiv mul L (curveUnitsHom (algebraMap F L) t)) =
    towerPoints K F L A (mapFieldPoints i (curveFieldEquiv mul F t))
  rw [← curveFieldEquiv_nat mul L F t]
  exact congrArg Additive.ofMul (Category.assoc (towerArrow K F L) (curveFieldEquiv mul F t).toMul i)
#print axioms chainSigmaSectionKernel
end Q484.JointCrystal
