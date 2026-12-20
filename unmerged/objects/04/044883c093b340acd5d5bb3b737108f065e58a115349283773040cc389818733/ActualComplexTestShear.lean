import Q484.HeightFull.ActualAffineCoordinateSmoothTensor
import Q484.HeightFull.ActualAffineCoordinateTest
open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ]
local notation "D₀" => Over (Spec (.of K))
local notation "C₀" => Over.mk (fieldSpecMap K ℂ)
variable {X Y B : Over (Spec (CommRingCat.of K))} [GrpObj B]

theorem axesShearSmooth (g : Y ⟶ B) [Smooth Y.hom] :
    Smooth ((fst B Y) * (snd B Y ≫ g)).left := by
  let a := lift (fst B Y * (snd B Y ≫ g)) (snd B Y)
  let b := lift (fst B Y * (snd B Y ≫ g)⁻¹) (snd B Y)
  have ha : a ≫ b = 𝟙 _ := by
    ext <;> simp [a,b,MonObj.comp_mul,GrpObj.comp_inv]
  have hb : b ≫ a = 𝟙 _ := by
    ext <;> simp [a,b,MonObj.comp_mul,GrpObj.comp_inv]
  haveI : IsIso a := ⟨b,ha,hb⟩
  haveI : IsIso a.left := inferInstanceAs (IsIso ((Over.forget _).map a))
  have h : a ≫ fst B Y = fst B Y * (snd B Y ≫ g) := by simp [a]
  rw [← h]
  change Smooth (a.left ≫ Limits.pullback.fst B.hom Y.hom)
  infer_instance

theorem axesSmooth (f : X ⟶ B) (g : Y ⟶ B) [Smooth f.left] [Smooth Y.hom] :
    Smooth ((fst X Y ≫ f) * (snd X Y ≫ g)).left := by
  let t : Y ⟶ Y := 𝟙 Y
  haveI : Smooth t.left := inferInstanceAs (Smooth (𝟙 Y.left))
  haveI := actualAffineCoordinateSmoothTensor f t
  haveI := axesShearSmooth g
  have he : (f ⊗ₘ 𝟙 Y) ≫ (fst B Y * (snd B Y ≫ g)) =
      (fst X Y ≫ f) * (snd X Y ≫ g) := by simp [MonObj.comp_mul]
  rw [← he]
  change Smooth ((f ⊗ₘ 𝟙 Y).left ≫ (fst B Y * (snd B Y ≫ g)).left)
  infer_instance

theorem axesPreimage (f : X ⟶ B) [Smooth f.left] (W : B.left.Opens)
    (hd : Dense (W : Set B.left)) : Dense ((f.left ⁻¹ᵁ W : X.left.Opens) : Set X.left) := by
  apply dense_iff_inter_open.mpr
  intro U hu hn
  obtain ⟨_,⟨x,hx,rfl⟩,hw⟩ := dense_iff_inter_open.mp hd _ (f.left.isOpenMap U hu) (hn.image f.left)
  exact ⟨x,hx,hw⟩

theorem axesMeet {T : Scheme.{0}} {U V : T.Opens}
    (a : Dense (U : Set T)) (b : Dense (V : Set T)) : Dense ((U ⊓ V : T.Opens) : Set T) := by
  apply dense_iff_inter_open.mpr
  intro W hw hn
  obtain ⟨x,⟨hx,hu⟩,hv⟩ := dense_iff_inter_open.mp b _ (hw.inter U.isOpen)
    (dense_iff_inter_open.mp a W hw hn)
  exact ⟨x,hx,hu,hv⟩
#print axioms axesSmooth
#print axioms axesPreimage
#print axioms axesMeet
end Q484.HeightFull.ActualVectorAtlas

