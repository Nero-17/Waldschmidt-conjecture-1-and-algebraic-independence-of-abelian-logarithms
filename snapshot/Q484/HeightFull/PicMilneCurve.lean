import Q484.HeightFull.ActionJinOrigin
import Q484.HeightFull.PicIdealBost

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Main Q484.JointCrystal
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddSection Q484.AddChange Q484.HeightGrid Q484.Height
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj Classical
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionJinModel.smooth
  ActionJinModel.integral ActionJinModel.closed
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [(markedShort g₂ g₃).IsElliptic]
local notation "WC" => (((markedShort g₂ g₃).baseChange K).baseChange ℂ).toProjective

/-- Milne, Elliptic Curves, II.2–3, on the nonsingular short model.
The same multiplication is used before and after every embedding. -/
def PicMilnePlane : Prop :=
  ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
    ActionJinOrigin jin ∧
    ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple WC,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases (WC).a₄ P.val Q.val R.val

theorem picMilneSquare {a b : K} (jin : ActionJinModel a b)
    (rigid : ∀ A : AbelianVariety K, ActionSquareRigidity A.variety) :
    ActionSquareRigidity jin.X := by
  letI := vectorPlaneProper K
  haveI : IsProper jin.X.hom := by
    rw [← jin.overEq]
    infer_instance
  haveI : GeometricallyConnected jin.X.hom := by
    constructor
    intro F _ y Z fst snd sq
    haveI : IrreducibleSpace Z :=
      GeometricallyIrreducible.geometrically_irreducibleSpace y fst snd sq
    infer_instance
  let A : AbelianVariety K := { variety := jin.X, connected := by infer_instance }
  exact rigid A

theorem picMilneCurve (plane : PicMilnePlane g₂ g₃)
    (rigid : ∀ A : AbelianVariety K, ActionSquareRigidity A.variety)
    (classification : ∀ (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
      (B : AbelianVariety K) (e : jin.X ≅ B.variety),
      IsMonHom e.hom → IsMonHom e.inv → PicIdealBostOne B) :
    ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
      ActionJinFM jin ∧ ActionSilverman g₂ g₃ jin ∧ ActionSquareRigidity jin.X := by
  obtain ⟨jin,origin,formula⟩ := plane
  refine ⟨jin, picIdealBostFM jin (classification jin), ?_, picMilneSquare jin rigid⟩
  apply actionJinOrigin g₂ g₃ jin origin
  intro _
  refine ⟨μ[jin.X], ?_, ?_, formula⟩
  · intro T x
    exact mul_one x
  · intro T x
    exact one_mul x

#print axioms picMilneSquare
#print axioms picMilneCurve
end Q484.HeightFull
