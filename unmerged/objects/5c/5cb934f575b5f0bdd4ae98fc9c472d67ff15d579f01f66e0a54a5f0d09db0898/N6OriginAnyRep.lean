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
theorem n6OriginAnyRep {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}
    (g₂ g₃ : K) [(markedShort g₂ g₃).IsElliptic]
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (axes : ∀ op : A.variety ⊗ A.variety ⟶ A.variety,
      (∀ (T : Over (Spec (.of K))) (x : T ⟶ A.variety), lift x (1 : T ⟶ A.variety) ≫ op = 1) →
      (∀ (T : Over (Spec (.of K))) (x : T ⟶ A.variety), lift (1 : T ⟶ A.variety) x ≫ op = 1) → op = 1)
    (source : N6MilnePlaneSource g₂ g₃)
    (same : ∀ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinOrigin jin → ∃ i : A.variety ≅ jin.X, i.hom.left ≫ jin.i = e ∧
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.hom = 1)
    (σ : K →+* ℂ) : letI := σ.toAlgebra
    N6OriginRepresentative (A:=A) e := by
  obtain ⟨jin,org,law,_⟩ := n6OriginJinArch g₂ g₃ source
  obtain ⟨i,hi,unit⟩ := same jin org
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
    rw [← actualBostJinIsoAxes i unit axes,Over.comp_left,Category.assoc,hi]
    exact hr
#print axioms n6OriginAnyRep
end Q484.HeightFull

