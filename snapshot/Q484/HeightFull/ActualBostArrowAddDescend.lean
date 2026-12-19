import Q484.HeightFull.ActualBostArrowAddCover
import Q484.HeightFull.ActualBostArrowAddFiber
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {K L : Type} [Field K] [Field L] [Algebra K L] {A : AbelianVariety K}
  {E F : VectorExtension A} {b : Fin F.degree → L}

theorem actualBostArrowAddDescend (hd : E.degree = 1) (u : ActualBostTranslation E F b)
    {W : Over (Spec (.of K))} (s : W ⟶ Over.mk (fieldSpecMap K L)) (q r : W ⟶ A.variety) :
    ∃ d : W ⟶ F.total, d ≫ F.projection = 1 ∧
      ∀ (T : Over (Spec (.of K))) (a : T ⟶ W) (x y : T ⟶ E.total), x ≫ E.projection = a ≫ q →
        y ≫ E.projection = a ≫ r → a ≫ d = u.defect (a ≫ s) x y := by
  obtain ⟨P,p,e,g,hp,he,hg,li⟩ := actualBostArrowAddDouble E q r
  let f := u.defect (p ≫ s) e g
  have hc : ∀ {Y : Scheme.{0}} (a c : Y ⟶ P.left), a ≫ p.left = c ≫ p.left → a ≫ f.left = c ≫ f.left := by
    intro Y a c h
    let T := Over.mk (a ≫ P.hom)
    let i : T ⟶ P := Over.homMk a rfl
    let j : T ⟶ P := Over.homMk c (by
      change c ≫ P.hom = a ≫ P.hom
      rw [← Over.w p,← Category.assoc,← Category.assoc,h])
    have hij : i ≫ p = j ≫ p := Over.OverMorphism.ext h
    have hf : i ≫ f = j ≫ f := by
      unfold f
      rw [u.defectNat,u.defectNat,← Category.assoc,hij,Category.assoc]
      apply u.defectFiber hd
      · rw [Category.assoc,Category.assoc,he,← Category.assoc,hij,Category.assoc]
      · rw [Category.assoc,Category.assoc,hg,← Category.assoc,hij,Category.assoc]
    exact congrArg (fun m : T ⟶ F.total => m.left) hf
  let l := EffectiveEpi.desc p.left f.left hc
  have hl : p.left ≫ l = f.left := EffectiveEpi.fac _ _ hc
  let d : W ⟶ F.total := Over.homMk l (by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc,hl,Over.w,Over.w])
  have hd' : p ≫ d = f := Over.OverMorphism.ext hl
  refine ⟨d,?_,?_⟩
  · have hf : p ≫ d ≫ F.projection = p ≫ (1 : W ⟶ A.variety) := by
      rw [← Category.assoc,hd',MonObj.comp_one]
      exact u.defectProj _ _ _
    apply Over.OverMorphism.ext
    apply (cancel_epi p.left).mp
    exact congrArg (fun m : P ⟶ A.variety => m.left) hf
  · intro T a x y hx hy
    obtain ⟨i,ip,ie,ig⟩ := li T a x y hx hy
    rw [← ip,Category.assoc,hd']
    unfold f
    rw [u.defectNat,ie,ig,Category.assoc]
end
end Q484.HeightFull
