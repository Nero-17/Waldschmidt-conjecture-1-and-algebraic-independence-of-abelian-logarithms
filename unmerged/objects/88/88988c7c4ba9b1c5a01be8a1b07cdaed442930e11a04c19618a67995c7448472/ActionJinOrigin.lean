import Q484.HeightFull.ActionArchSilverman
import Q484.HeightFull.VectorCubicClassical
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory


def ActionJinOrigin {a b : K} (jin : ActionJinModel a b) : Prop :=
  ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X).left ≫ jin.i) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3)

def ActionSilvermanMarked (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) : Prop :=
  ActionJinOrigin jin →
  ∃ op : jin.X ⊗ jin.X ⟶ jin.X,
    (∀ (T : Over (Spec (.of K))) (x : T ⟶ jin.X), lift x (1 : T ⟶ jin.X) ≫ op = x) ∧
    (∀ (T : Over (Spec (.of K))) (x : T ⟶ jin.X), lift (1 : T ⟶ jin.X) x ≫ op = x) ∧
    ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple WC,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((lift x y ≫ op).left ≫ jin.i) R.val →
        vectorCubicCases (WC).a₄ P.val Q.val R.val

theorem actionJinNormalized [Algebra K ℂ]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X) :
    ∃ P : ellipticTriple WC, Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val := by
  obtain ⟨g,c,s,h,e,_,_,he⟩ := actionCubicJin jin
  let W := markedShort g₂ g₃
  let A := vectorCubicAbelianClassical W.a₄ W.a₆ (vectorCubicConnected W.a₄ W.a₆)
  let j : A.variety.left ⟶ space (Fin 3) K := vectorCubicEmbedding W.a₄ W.a₆
  have ha : (WC).a₁ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hb : (WC).a₂ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hc : (WC).a₃ = 0 := by simp [markedShort,WeierstrassCurve.baseChange,WeierstrassCurve.map]
  have hd : (WC).a₄ = algebraMap K ℂ W.a₄ := (IsScalarTower.algebraMap_apply K K ℂ _).symm
  have hf : (WC).a₆ = algebraMap K ℂ W.a₆ := (IsScalarTower.algebraMap_apply K K ℂ _).symm
  obtain ⟨P,hp⟩ := vectorPlaneTriple (A := A) j WC
    (vectorCubicEquation (A := A) j rfl W.a₄ W.a₆ (vectorCubicClosed W.a₄ W.a₆).2.2.1 WC ha hb hc hd hf)
  let y : A.pointsOver ℂ := Additive.ofMul (x ≫ e.hom)
  refine ⟨P y, ?_⟩
  rw [← he, ← Category.assoc]
  exact hp y

theorem actionJinOrigin (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (origin : ActionJinOrigin jin) (law : ActionSilvermanMarked g₂ g₃ jin) :
    ActionSilverman g₂ g₃ jin := by
  obtain ⟨op,l,r,formula⟩ := law origin
  refine ⟨op,l,r,?_⟩
  intro σ
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  intro x y
  obtain ⟨P,hp⟩ := actionJinNormalized g₂ g₃ jin x
  obtain ⟨Q,hq⟩ := actionJinNormalized g₂ g₃ jin y
  obtain ⟨R,hr⟩ := actionJinNormalized g₂ g₃ jin (lift x y ≫ op)
  exact ⟨P,Q,R,hp,hq,hr,formula σ x y P Q R hp hq hr⟩

#print axioms actionJinNormalized
#print axioms actionJinOrigin
end Q484.HeightFull
