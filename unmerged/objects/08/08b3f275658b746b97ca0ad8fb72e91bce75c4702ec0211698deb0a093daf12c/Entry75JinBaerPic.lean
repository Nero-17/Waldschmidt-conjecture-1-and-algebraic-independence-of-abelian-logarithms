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
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ActionMilneModel.hinc
variable {H H₀ : Over (Spec (.of L))}
  [GrpObj H] [GrpObj H₀] [IsCommMonObj H₀]

theorem entry75JinBaerPic [Algebra L ℂ]
    {G₀ G X Y : Over (Spec (.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj G] [IsCommMonObj G] [IsCommMonObj H] [GrpObj X] [IsCommMonObj X]
    [GrpObj Y] [IsCommMonObj Y] 
    (A : AbelianVariety L) (N : ℕ)
    (p₀ : G₀ ⟶ A.variety) (q₀ : H₀ ⟶ A.variety) [IsMonHom p₀] [IsMonHom q₀]
    (w₁ : G ⟶ G₀) (p : G ⟶ A.variety) [IsMonHom w₁] [IsMonHom p]
    (w₂ : H ⟶ H₀) (q : H ⟶ A.variety) [IsMonHom w₂] [IsMonHom q]
    (pg : IsPullback w₁ p p₀ (A.multiplication (N : ℤ)))
    (ph : IsPullback w₂ q q₀ (A.multiplication (N : ℤ)))
    (e : A.variety.left ⟶ space (Fin 3) L)
    {zG zH zY zR : schemePoints A.variety (Over.mk (fieldSpecMap L ℂ))}
    (mG : ActionMilneModel (C := A) p₀ e zG) (mH : ActionMilneModel (C := A) q₀ e zH)
    (sectionMap : A.variety ⟶ H₀) [IsMonHom sectionMap]
    (hs : sectionMap ≫ q₀ = A.multiplication (N : ℤ))
    (u : X ⟶ G) (v : X ⟶ H) [IsMonHom u] [IsMonHom v] (sq : IsPullback u v p q)
    (r : Y ⟶ A.variety) [IsMonHom r] (mY : ActionMilneModel (C := A) r e zY)
    {X₀ R₀ R : Over (Spec (.of L))}
    [GrpObj X₀] [IsCommMonObj X₀] [GrpObj R₀] [IsCommMonObj R₀] [GrpObj R] [IsCommMonObj R]
    (u₀ : X₀ ⟶ G₀) (v₀ : X₀ ⟶ H₀) [IsMonHom u₀] [IsMonHom v₀]
    (orig : IsPullback u₀ v₀ p₀ q₀)
    (pR : R₀ ⟶ A.variety) [IsMonHom pR] (mR : ActionMilneModel (C := A) pR e zR)
    (tensor : X₀ ⟶ R₀) (baseQ : tensor ≫ pR = u₀ ≫ p₀)
    (shift : ∀ U (x z : U ⟶ X₀) (a b : U ⟶ schemeTorus L Unit),
      z ≫ u₀ = a ≫ mG.inc → z ≫ v₀ = b ≫ mH.inc →
      (x*z) ≫ tensor = (x ≫ tensor) * ((a*b) ≫ (show schemeTorus L Unit ⟶ R₀ from mR.inc)))
    (norm : (1 : fieldSource L ⟶ X₀) ≫ tensor = 1)
    (w : R ⟶ R₀) (rR : R ⟶ A.variety) [IsMonHom w] [IsMonHom rR]
    (pr : IsPullback w rR pR (A.multiplication (N : ℤ)))
    (a : schemeTorus L Unit ⟶ G) (ha : a ≫ w₁ = mG.inc) (ha' : a ≫ p = 1)
    (i : schemeTorus L Unit ⟶ R) (hi : i ≫ w = mR.inc) (hi' : i ≫ rR = 1)
    (eG : G ≅ Y) (eR : R ≅ Y) (eg : eG.hom ≫ r = p) (er : eR.hom ≫ r = rR)
    (sg : ∀ U (x : U ⟶ G) (t : U ⟶ schemeTorus L Unit),
      (x * (t ≫ a)) ≫ eG.hom = (x ≫ eG.hom) * (t ≫ mY.inc))
    (sr : ∀ U (x : U ⟶ R) (t : U ⟶ schemeTorus L Unit),
      (x * (t ≫ i)) ≫ eR.hom = (x ≫ eR.hom) * (t ≫ mY.inc))
    (ng : (1 : fieldSource L ⟶ G) ≫ eG.hom = 1)
    (nr : (1 : fieldSource L ⟶ R) ≫ eR.hom = 1)
    :
    ∃ κ : (mapFieldPoints (L := L) q₀).ker ≃+ Additive Lˣ,
    (∀ a, (κ.symm a).val.toMul = schemeTorusPoints L L Unit (fun _ => a.toMul) ≫ mH.inc) ∧
    ∃ (_ : IsMonHom eG.hom) (_ : IsMonHom eR.hom),
    ∃ F : baerFibre (mapFieldPoints (L := L) p₀) (mapFieldPoints (L := L) q₀) →+ fieldRows R₀ L,
    ∃ overSum : ∀ z, mapFieldPoints pR (F z) = mapFieldPoints p₀ z.val.1,
    ∃ C : CurveBaerDiagram L (fieldRows Y L),
    ∀ (base : fieldRows A.variety L) (z : baerFibre (mapFieldPoints (L := L) p₀) (mapFieldPoints (L := L) q₀))
      (h : N • base = mapFieldPoints p₀ z.val.1),
      C.Evaluates
        (curveComparisonPoints A N pR w rR pr eR
          (baerPoint N (mapFieldPoints pR) base (F z) (h.trans (overSum z).symm)))
        (curveComparisonPoints A N p₀ w₁ p pg eG
          (baerPoint N (mapFieldPoints p₀) base z.val.1 h))
        (mapFieldPoints (show schemeTorus L Unit ⟶ Y from mY.inc) (entry75JinBaerTheta L (κ ⟨z.val.2 - mapFieldPoints sectionMap base,by
          change mapFieldPoints q₀ (z.val.2 - mapFieldPoints sectionMap base) = 0
          rw [map_sub,show mapFieldPoints q₀ (mapFieldPoints sectionMap base) = N • base by
            rw [← curve_multiply_points A N]
            change Additive.ofMul ((base.toMul ≫ sectionMap) ≫ q₀) = _
            rw [Category.assoc,hs]; rfl,h,z.property,sub_self]⟩))) := by
  letI : IsAffine (schemeTorus L Unit).left := by change IsAffine (Spec (.of (torusRing L Unit))); infer_instance
  letI := mG.hinc
  letI := mH.hinc
  letI := mY.hinc
  letI := mR.hinc
  obtain ⟨_,za,ka⟩ := windowMilneKernel mG
  obtain ⟨mb,zb,kb⟩ := windowMilneKernel mH
  obtain ⟨mj,zero,dst⟩ := windowMilneKernel mY
  obtain ⟨mi,_,kr⟩ := windowMilneKernel mR
  have hp : curveHasSections p₀ := windowMilneSections mG
  have hq : curveHasSections q₀ := windowMilneSections mH
  have hpR : curveHasSections pR := windowMilneSections mR
  obtain ⟨inc,hU,hV⟩ := curve_fibre_inclusion p₀ q₀ u₀ v₀ orig (show schemeTorus L Unit ⟶ G₀ from mG.inc) (show schemeTorus L Unit ⟶ H₀ from mH.inc) za zb
  letI : IsMonHom tensor := entry75JinBaerPicHom A (u₀ ≫ p₀) pR (hp.fibre hq orig)
    inc (show schemeTorus L Unit ⟶ R₀ from mR.inc) (curve_fibre_kernel A p₀ q₀ u₀ v₀ orig (show schemeTorus L Unit ⟶ G₀ from mG.inc) (show schemeTorus L Unit ⟶ H₀ from mH.inc) ka kb inc hU hV)
    kr tensor baseQ ((prod.fst * prod.snd) ≫ (show schemeTorus L Unit ⟶ R₀ from mR.inc)) (by
      intro U x t
      rw [← Category.assoc,MonObj.comp_mul]
      exact shift U x (t ≫ inc) (t ≫ prod.fst) (t ≫ prod.snd)
        (by rw [Category.assoc,hU,Category.assoc]) (by rw [Category.assoc,hV,Category.assoc])) norm
  have hkernel : ∀ s : schemeTorus L Unit ⨯ schemeTorus L Unit ⟶ X₀,
      s ≫ u₀ = prod.fst ≫ mG.inc → s ≫ v₀ = prod.snd ≫ mH.inc →
      s ≫ tensor = (prod.fst * prod.snd) ≫ (show schemeTorus L Unit ⟶ R₀ from mR.inc) := by
    intro s hs ht
    simpa only [one_mul,MonObj.one_comp] using shift _ 1 s prod.fst prod.snd hs ht
  obtain ⟨κ,hk,inv⟩ := entry75JinBaerUnit q₀ (show schemeTorus L Unit ⟶ H₀ from mH.inc) zb kb
  refine ⟨κ,inv,?_⟩
  letI : IsMonHom (Iso.refl R₀).hom := by change IsMonHom (𝟙 R₀); infer_instance
  exact entry75JinBaerRigid A N p₀ q₀ w₁ p w₂ q pg ph hp hq (show schemeTorus L Unit ⟶ G₀ from mG.inc) (show schemeTorus L Unit ⟶ H₀ from mH.inc) za zb ka kb
    sectionMap hs u v sq (show schemeTorus L Unit ⟶ Y from mY.inc) r dst zero u₀ v₀ orig tensor pR (show schemeTorus L Unit ⟶ R₀ from mR.inc) baseQ hkernel
    pR (show schemeTorus L Unit ⟶ R₀ from mR.inc) (Iso.refl R₀) (Category.id_comp _) (Category.comp_id _)
    w rR pr hpR kr a ha ha' i hi hi' eG eR eg er sg sr ng nr (entry75JinBaerTheta L) κ hk

#print axioms entry75JinBaerPic
end Q484.JointCrystal
