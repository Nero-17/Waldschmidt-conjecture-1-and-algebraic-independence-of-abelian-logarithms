import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorCubicOrigin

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
def N6MilnePlaneSource : Prop :=
  ∃ jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆,
    ∀ σ : K →+* ℂ, letI := σ.toAlgebra; letI := vectorArchShortElliptic g₂ g₃ σ
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple WC,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases (WC).a₄ P.val Q.val R.val

theorem n6MilnePlaneSource (source : N6MilnePlaneSource g₂ g₃) :
    PicMilnePlane g₂ g₃ := by
  obtain ⟨jin,formula⟩ := source
  refine ⟨jin,?_,formula⟩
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
  let σ : K →+* ℂ :=
    (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  letI := σ.toAlgebra
  letI := vectorArchShortElliptic g₂ g₃ σ
  have coord : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple WC,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ jin.i) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ jin.i) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ jin.i) R.val →
      vectorCubicCases (WC).a₄ P.val Q.val R.val := by
    intro x y
    exact formula σ x.toMul y.toMul
  exact (vectorCubicOrigin (A:=A) (F:=K) jin.i (markedShort g₂ g₃)
    jin.overEq jin.support rfl rfl rfl coord).2

#print axioms n6MilnePlaneSource
end Q484.HeightFull
