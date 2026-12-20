import Q484.JointCrystal.Entry75JinBaerRigid
import Q484.JointCrystal.Entry75JinBaerKappa
import Q484.SingleCrystal.WindowLineSections
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height Q484.Readout Q484.HeightFull Q484.Mixed
open Q484.Projection.ProjectiveChart
attribute [local instance] curve_multiply_hom WindowTorus.group WindowTorus.comm
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {L : Type} [Field L]

theorem entry75JinBaerPicHom {X Y S T : Over (Spec (.of L))}
    [GrpObj X] [IsCommMonObj X] [GrpObj Y] [IsCommMonObj Y]
    [GrpObj T] [IsCommMonObj T] [IsAffine T.left]
    (A : AbelianVariety L)
    (p : X ⟶ A.variety) (r : Y ⟶ A.variety) [IsMonHom p] [IsMonHom r]
    (sections : curveHasSections p)
    (i : S ⟶ X) (j : T ⟶ Y) [Mono j] [IsMonHom j]
    (ker : ∀ U (x : U ⟶ X), x ≫ p = 1 → ∃ z, z ≫ i = x)
    (dst : ∀ U (z : U ⟶ Y), z ≫ r = 1 → ∃ t, t ≫ j = z)
    (f : X ⟶ Y) (hf : f ≫ r = p)
    (act : S ⟶ Y)
    (shift : ∀ U (x : U ⟶ X) (t : U ⟶ S),
      (x * (t ≫ i)) ≫ f = (x ≫ f) * (t ≫ act))
    (norm : (1 : fieldSource L ⟶ X) ≫ f = 1) :
    IsMonHom f := by
  obtain ⟨d,hd⟩ := curve_defect f p r j hf dst
  obtain ⟨δ,hδ⟩ := curveDefectDescent p sections i j ker f act shift d
    (fun _ x y => curve_defect_eval f j d hd x y)
  have h0 : prod.lift (1 : fieldSource L ⟶ X) 1 ≫ prod.map p p =
      prod.lift (1 : fieldSource L ⟶ A.variety) 1 := by
    apply prod.hom_ext
    · rw [Category.assoc,prod.map_fst,prod.lift_fst_assoc,MonObj.one_comp,prod.lift_fst]
    · rw [Category.assoc,prod.map_snd,prod.lift_snd_assoc,MonObj.one_comp,prod.lift_snd]
  have h1 : δ = 1 := by
    apply curve_product_rigid A T
    rw [← h0,Category.assoc,hδ]
    apply (cancel_mono j).mp
    rw [curve_defect_eval f j d hd,MonObj.one_comp,curveDefect,one_mul,norm,one_mul,
      div_eq_mul_inv,mul_inv_cancel]
  apply curve_monHom_of_defect f j d hd
  rw [← hδ,h1,MonObj.comp_one]

#print axioms entry75JinBaerPicHom

end Q484.JointCrystal
