import Q484.HeightFull.ActualRigidAxes
import Q484.HeightFull.ActualBostJinUnique
import Q484.HeightFull.N6OriginJinArch
namespace Q484.HeightFull
open Q484.Main Q484.Curve Q484.AddGraph Q484.AddChange Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Projection.ProjectiveChart
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
theorem n6OriginAnyRigid {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (source : N6MilnePlaneSource g₂ g₃)
    (same : ∀ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinOrigin jin → ∃ i : A.variety ≅ jin.X, i.hom.left ≫ jin.i = e ∧
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.hom = 1)
    (σ : K →+* ℂ) : letI := σ.toAlgebra
    N6OriginRepresentative (A:=A) e := by
  obtain ⟨jin,org,law,_⟩ := n6OriginJinArch g₂ g₃ source
  obtain ⟨i,hi,unit⟩ := same jin org
  letI := vectorPlaneProper K
  haveI : IsProper jin.X.hom := by
    rw [← jin.overEq]
    letI := jin.closed
    infer_instance
  letI := jin.integral
  have origin' : (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.inv = 1 := by
    rw [← unit,Category.assoc,i.hom_inv_id,Category.comp_id]
  have mul (T : Over (Spec (.of K))) (x y : T ⟶ A.variety) :
      (x*y) ≫ i.hom = (x ≫ i.hom) * (y ≫ i.hom) := by
    apply (cancel_mono i.inv).mp
    have hm := actualBostJinIsoAxes i.symm origin' actualRigidAxes T (x ≫ i.hom) (y ≫ i.hom)
    change ((x ≫ i.hom) * (y ≫ i.hom)) ≫ i.inv = _ at hm
    rw [hm]
    simp
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  let W := ((markedShort g₂ g₃).baseChange K).baseChange ℂ
  refine ⟨W,inferInstance,?_⟩
  apply vectorCubicEquiv (A:=A) (F:=K) e (markedShort g₂ g₃) he image rfl rfl rfl
  intro x y P Q R hp hq hr
  apply law σ (Additive.ofMul (x.toMul ≫ i.hom)) (Additive.ofMul (y.toMul ≫ i.hom)) P Q R
  · change Normalized (L:=ℂ) (K:=K) (I:=Fin 3) ((x.toMul ≫ i.hom).left ≫ jin.i) P.val
    rwa [Over.comp_left,Category.assoc,hi]
  · change Normalized (L:=ℂ) (K:=K) (I:=Fin 3) ((y.toMul ≫ i.hom).left ≫ jin.i) Q.val
    rwa [Over.comp_left,Category.assoc,hi]
  · change Normalized (L:=ℂ) (K:=K) (I:=Fin 3) (((x.toMul ≫ i.hom) * (y.toMul ≫ i.hom)).left ≫ jin.i) R.val
    rw [← mul,Over.comp_left,Category.assoc,hi]
    exact hr
#print axioms n6OriginAnyRigid
end Q484.HeightFull



