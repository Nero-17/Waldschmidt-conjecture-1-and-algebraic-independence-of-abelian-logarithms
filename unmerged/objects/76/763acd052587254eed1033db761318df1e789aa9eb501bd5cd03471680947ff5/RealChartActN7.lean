import Q484.Crystal.ExceptionNeroSpecialN7ChartAct
import Q484.Crystal.ExceptionNeroOpenChart
import Q484.Crystal.ExceptionDeuringRealChordN7
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency true
variable {L K H : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  [Field K] [AddCommGroup H] [Module K H]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem firstDeuringRealChartActN7
    (D : A.left.Opens)
    (e : Over.mk (Spec.algebraMap L V.CoordinateRing) ≅ Over.mk (D.ι ≫ A.hom))
    (hD : (D : Set A.left) = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : let read := fun (P : V.Point) (hp : P ≠ 0) =>
        exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hp⟩) ≫ exceptionNeroOpenChart V D e
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u)))
          (V.addY x u y ((y - v) / (x - u))),
        read (Point.some _ _ r) (by intro h; cases h) =
          read (Point.some x y p) (by intro h; cases h) *
          read (Point.some u v q) (by intro h; cases h))
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom) :
    ∃ (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A)
      (_ : j = exceptionNeroOpenChart V D e) (_ : IsOpenImmersion j.left)
      (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
      (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
             ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
               x ≠ u → i (Point.some x y p + Point.some u v q) =
                 i (Point.some x y p) * i (Point.some u v q)),
    ∃ action : traceEndRing V →+ Module.End K H,
      ∀ s : traceEndRing V, ∀ a : A ⟶ A,
        (∀ q : T ⟶ A, (traceCurveChord V j image law (q ≫ a)).toAdd =
          s.val (traceCurveChord V j image law q).toAdd) →
        specialN7Read F x x a = action s := by
  let j := exceptionNeroOpenChart V D e
  have image := (exceptionNeroOpenChart_range V D e).trans hD
  have law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
             ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
               x ≠ u → i (Point.some x y p + Point.some u v q) =
                 i (Point.some x y p) * i (Point.some u v q) :=
    firstDeuringRealChordChartN7 V j image formula
  refine ⟨j,rfl,inferInstance,image,law,?_⟩
  exact specialN7ChartAct V j image law F x primitive

#print axioms firstDeuringRealChartActN7
end Q484.Crystal.NeroFirstCopy
