import Q484.Crystal.ExceptionNeroSpecialN7ChartIso23

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7AffineRead23
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (x : T ⟶ A) (P : V.Point)
    (origin : P = 0 → x = 1)
    (chart : P ≠ 0 → ∃ f : T ⟶ Over.mk (Spec.algebraMap L V.CoordinateRing),
      f ≫ j = x ∧ ∀ b : Bool,
        ((Scheme.ΓSpecIso (.of V.CoordinateRing)).inv ≫ f.left.appTop ≫
          (Scheme.ΓSpecIso (.of L)).hom) (traceRingCoords V b) = affineCoords V P b) :
    (traceCurveChord V j image law x).toAdd = P := by
  by_cases h : P = 0
  · rw [origin h, map_one, h]
    rfl
  obtain ⟨f, rfl, hf⟩ := chart h
  have read := traceReadChart V j (traceCurveChord V j image law)
    (traceCurveChord_apply V j image law) f
  apply affineCoords_inj V read.1 h
  funext b
  exact (read.2 b).symm.trans (hf b)

theorem specialN7AffinePair23 {X Y U : Type*}
    (x : X) (y : Y) (readX : X → V.Point) (readY : Y → U)
    (P : V.Point) (Q : U) (src : V.Point → U)
    (hx : readX x = P) (hy : readY y = Q) (marked : Q = src P) :
    readY y = src (readX x) := by
  rw [hx, hy, marked]

#print axioms specialN7AffineRead23
#print axioms specialN7AffinePair23
end Q484.Crystal.NeroFirstCopy
