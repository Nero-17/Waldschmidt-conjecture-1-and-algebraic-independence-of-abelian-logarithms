import Q484.HeightFull.DescendLocalArrows
import Q484.HeightFull.GoodOpenGroup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull
open Q484.Height Q484.Spread
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {S T B : Scheme.{0}} {b : B ⟶ S} {t : T ⟶ S} {k : B ⟶ T}
  {X Y : Over S}

def descendOverRaw (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) :
    pullback b X.hom ⟶ pullback b Y.hom :=
  (pullbackSymmetry b X.hom).hom ≫ a.left ≫ (pullbackSymmetry b Y.hom).inv

theorem descendOverRawBase (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y) :
    descendOverRaw a ≫ pullback.fst b Y.hom = pullback.fst b X.hom := by
  have ha : a.left ≫ pullback.snd Y.hom b = pullback.snd X.hom b := Over.w a
  simp only [descendOverRaw,Category.assoc,pullbackSymmetry_inv_comp_fst,ha,
    pullbackSymmetry_hom_comp_snd]

theorem descendOverArrow (h : k ≫ t = b)
    (a : (Over.pullback b).obj X ⟶ (Over.pullback b).obj Y)
    (g : pullback t X.hom ⟶ Y.left)
    (hw : g ≫ Y.hom = pullback.snd t X.hom ≫ X.hom)
    (he : baseProjection k X.hom h ≫ g = descendOverRaw a ≫ pullback.snd b Y.hom) :
    ∃ d : (Over.pullback t).obj X ⟶ (Over.pullback t).obj Y,
      (Over.pullback k).map d ≫ (goodOpenIso Y t k b h).hom =
        (goodOpenIso X t k b h).hom ≫ a := by
  let z := (pullbackSymmetry t X.hom).inv ≫ g
  have hz : z ≫ Y.hom = pullback.snd X.hom t ≫ t := by
    unfold z
    rw [Category.assoc,hw,← Category.assoc,pullbackSymmetry_inv_comp_snd,pullback.condition]
  let d : (Over.pullback t).obj X ⟶ (Over.pullback t).obj Y :=
    Over.homMk (pullback.lift _ _ hz) (pullback.lift_snd _ _ hz)
  have hd : d.left ≫ pullback.fst Y.hom t = z := pullback.lift_fst _ _ hz
  let f := (goodOpenIso X t k b h).hom
  have h₁ : f.left ≫ pullback.snd X.hom b = pullback.snd ((Over.pullback t).obj X).hom k :=
    Over.w f
  have h₂ : f.left ≫ pullback.fst X.hom b =
      pullback.fst ((Over.pullback t).obj X).hom k ≫ pullback.fst X.hom t :=
    goodOpenIso_fst X t k b h
  have hc : (f.left ≫ (pullbackSymmetry b X.hom).inv) ≫ baseProjection k X.hom h =
      pullback.fst ((Over.pullback t).obj X).hom k ≫ (pullbackSymmetry t X.hom).inv := by
    apply pullback.hom_ext
    · simp only [baseProjection,Category.assoc,pullback.lift_fst,pullbackSymmetry_inv_comp_fst]
      rw [← Category.assoc (pullbackSymmetry b X.hom).inv,pullbackSymmetry_inv_comp_fst,
        ← Category.assoc,h₁]
      exact (pullback.condition (f := ((Over.pullback t).obj X).hom) (g := k)).symm
    · simp only [baseProjection,Category.assoc,pullback.lift_snd,pullbackSymmetry_inv_comp_snd,h₂]
  have hm : ((Over.pullback k).map d).left ≫ pullback.fst ((Over.pullback t).obj Y).hom k =
      pullback.fst ((Over.pullback t).obj X).hom k ≫ d.left := pullback.lift_fst _ _ _
  refine ⟨d,?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [Over.comp_left,Category.assoc,goodOpenIso_fst,← Category.assoc,hm,Category.assoc,hd]
    change _ ≫ (pullbackSymmetry t X.hom).inv ≫ g = (f.left ≫ a.left) ≫ _
    rw [← Category.assoc,← hc,Category.assoc,he]
    simp only [descendOverRaw,Category.assoc,pullbackSymmetry_inv_comp_snd,Iso.inv_hom_id_assoc]
  · exact (Over.w _).trans (Over.w _).symm

#print axioms descendOverArrow
end
end Q484.HeightFull
