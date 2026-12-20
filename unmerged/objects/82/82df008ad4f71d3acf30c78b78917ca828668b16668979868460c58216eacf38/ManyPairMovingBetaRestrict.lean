import Q484.JointCrystal.ManyPairMovingBeta
import Q484.JointCrystal.ManyPairEndpointLabel
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.CrystalFull
noncomputable section
set_option maxHeartbeats 2400000
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] {N m : ℕ}

def manyPairRestrictMap (v : killedBy (N*m) G ≃+ killedBy (N*m) H) :
    killedBy N G →+ killedBy N H := by
  let up : killedBy N G →+ killedBy (N*m) G :=
    { toFun := fun a => ⟨a.val,by
        change (N*m) • a.val = 0
        rw [mul_nsmul,show N • a.val = 0 from a.property,smul_zero]⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ((killedBy (N*m) H).subtype.comp (v.toAddMonoidHom.comp up)).codRestrict
    (killedBy N H) (fun a => by
      change N • (v (up a)).val = 0
      have h : N • up a = 0 := Subtype.ext (show N • a.val = 0 from a.property)
      rw [← AddSubgroup.coe_nsmul,← map_nsmul,h,map_zero]; rfl)

def manyPairRestrict (v : killedBy (N*m) G ≃+ killedBy (N*m) H) :
    killedBy N G ≃+ killedBy N H :=
  { manyPairRestrictMap v with
    invFun := manyPairRestrictMap v.symm
    left_inv := fun a => Subtype.ext (congrArg Subtype.val (v.symm_apply_apply
      ⟨a.val,by change (N*m) • a.val = 0; rw [mul_nsmul,show N • a.val = 0 from a.property,smul_zero]⟩))
    right_inv := fun a => Subtype.ext (congrArg Subtype.val (v.apply_symm_apply
      ⟨a.val,by change (N*m) • a.val = 0; rw [mul_nsmul,show N • a.val = 0 from a.property,smul_zero]⟩)) }

theorem manyPairRestrictPoint (v : killedBy (N*m) G ≃+ killedBy (N*m) H)
    (T : H) (ht : N • T = 0) :
    jetLabelPoint (manyPairRestrict v) T = jetLabelPoint v T := by
  rw [jetLabelPoint_val _ _ ht,jetLabelPoint_val v T (by rw [mul_nsmul,ht,smul_zero])]
  rfl

theorem manyPairRestrictLaw {k L : Type} [Field k] [DecidableEq k] [Field L] [DecidableEq L]
    (D : WeierstrassCurve k) (E : WeierstrassCurve L)
    (v : killedBy (N*m) E.toAffine.Point ≃+ killedBy (N*m) D.toAffine.Point)
    (B : D.toAffine.Point → L) (law : JetModelSlopeLaw D E v B) :
    JetModelSlopeLaw D E (manyPairRestrict v) B := by
  intro T U ht hu nt nu ne
  rw [manyPairRestrictPoint v T ht,manyPairRestrictPoint v U hu]
  exact law T U (by rw [mul_nsmul,ht,smul_zero]) (by rw [mul_nsmul,hu,smul_zero]) nt nu ne
#print axioms manyPairRestrictLaw
end
end Q484.JointCrystal
