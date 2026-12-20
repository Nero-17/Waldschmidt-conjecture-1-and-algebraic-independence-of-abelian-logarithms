import Q484.SingleCrystal.ChainRootPureKernel
import Q484.SingleCrystal.WindowTorusLaw
import Q484.JointCrystal.CurveBaerPointSum
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout
variable {L : Type} [Field L]

theorem entry75JinBaerKappa {T H A : Over (Spec (.of L))}
    [GrpObj T] [IsCommMonObj T] [GrpObj H] [IsCommMonObj H] [GrpObj A] [IsCommMonObj A]
    (q : H ⟶ A) [IsMonHom q] (b : T ⟶ H) [Mono b] [IsMonHom b]
    (zero : b ≫ q = 1)
    (ker : ∀ U (z : U ⟶ H), z ≫ q = 1 → ∃ t, t ≫ b = z)
    (θ : Additive Lˣ ≃+ fieldRows T L) :
    ∃ κ : (mapFieldPoints (L := L) q).ker ≃+ Additive Lˣ,
      ∀ z, mapFieldPoints b (θ (κ z)) = z.val := by
  let l : fieldRows T L →+ (mapFieldPoints (L := L) q).ker :=
    (mapFieldPoints b).codRestrict _ (fun t => by
      change Additive.ofMul ((t.toMul ≫ b) ≫ q) = Additive.ofMul (1 : _ ⟶ A)
      rw [Category.assoc,zero,MonObj.comp_one])
  have hl : Function.Bijective l := by
    constructor
    · intro x y h
      apply Additive.toMul.injective
      apply (cancel_mono b).mp
      exact congrArg (fun t : (mapFieldPoints (L := L) q).ker => t.val.toMul) h
    · intro x
      obtain ⟨t,ht⟩ := ker _ x.val.toMul (congrArg Additive.toMul
        (show mapFieldPoints q x.val = 0 from x.property))
      exact ⟨Additive.ofMul t,Subtype.ext (congrArg Additive.ofMul ht)⟩
  let e := AddEquiv.ofBijective l hl
  refine ⟨e.symm.trans θ.symm,?_⟩
  intro z
  change mapFieldPoints b (θ (θ.symm (e.symm z))) = _
  rw [θ.apply_symm_apply]
  exact congrArg Subtype.val (e.apply_symm_apply z)

#print axioms entry75JinBaerKappa
open Q484.Mixed
attribute [local instance] WindowTorus.group WindowTorus.comm
set_option backward.isDefEq.respectTransparency false
noncomputable def entry75JinBaerTheta (L : Type) [Field L] :
    Additive Lˣ ≃+ fieldRows (schemeTorus L Unit) L :=
  curveFieldEquiv (fun R _ _ x y => WindowTorus.point_mul L R Unit (fun _ => x) (fun _ => y)) L

theorem entry75JinBaerUnit {H A : Over (Spec (.of L))}
    [GrpObj H] [IsCommMonObj H] [GrpObj A] [IsCommMonObj A]
    (q : H ⟶ A) [IsMonHom q] (b : schemeTorus L Unit ⟶ H) [Mono b] [IsMonHom b]
    (zero : b ≫ q = 1)
    (ker : ∀ U (z : U ⟶ H), z ≫ q = 1 → ∃ t, t ≫ b = z) :
    ∃ κ : (mapFieldPoints (L := L) q).ker ≃+ Additive Lˣ,
      (∀ z, mapFieldPoints b (entry75JinBaerTheta L (κ z)) = z.val) ∧
      ∀ a, (κ.symm a).val.toMul = schemeTorusPoints L L Unit (fun _ => a.toMul) ≫ b := by
  obtain ⟨κ,hκ⟩ := chainRootPureKernel (F := L)
    (fun R _ _ x y => WindowTorus.point_mul L R Unit (fun _ => x) (fun _ => y)) b q zero ker
  refine ⟨κ,fun z => ?_,fun a => congrArg Additive.toMul (hκ a)⟩
  exact (hκ (κ z)).symm.trans (congrArg Subtype.val (κ.symm_apply_apply z))
#print axioms entry75JinBaerUnit
end Q484.JointCrystal
