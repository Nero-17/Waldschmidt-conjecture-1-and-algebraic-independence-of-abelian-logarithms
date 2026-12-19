import Q484.Crystal.ExceptionDeuringRealChordProductN7
import Q484.Crystal.ExceptionDeuringRealChordLiftN7

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 4500000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem firstDeuringRealChordLocalizedN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ) :
    let B := Localization.Away (firstDeuringChordDiffN7 L (traceRingCoords V false))
    let h := IsScalarTower.toAlgHom L (V.CoordinateRing ⊗[L] V.CoordinateRing) B
    let l := h.comp (Algebra.TensorProduct.includeLeft :
      V.CoordinateRing →ₐ[L] V.CoordinateRing ⊗[L] V.CoordinateRing)
    let r := h.comp (Algebra.TensorProduct.includeRight :
      V.CoordinateRing →ₐ[L] V.CoordinateRing ⊗[L] V.CoordinateRing)
    ∀ (m : V.CoordinateRing →ₐ[L] B),
    firstDeuringChordSpecN7 V m ≫ j =
      (firstDeuringChordSpecN7 V l ≫ j) * (firstDeuringChordSpecN7 V r ≫ j) →
    (∀ (f : B →ₐ[L] L) {x y u v : L},
      (f.comp l) (traceRingCoords V false) = x → (f.comp l) (traceRingCoords V true) = y →
      (f.comp r) (traceRingCoords V false) = u → (f.comp r) (traceRingCoords V true) = v →
      x ≠ u → (f.comp m) (traceRingCoords V false) = V.addX x u ((y - v) / (x - u)) ∧
        (f.comp m) (traceRingCoords V true) = V.addY x u y ((y - v) / (x - u))) →
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
      x ≠ u → i (Point.some x y p + Point.some u v q) =
        i (Point.some x y p) * i (Point.some u v q) := by
  intro B h l r m factor read
  refine firstDeuringRealChordCoordinatesN7 V j image ?_
  intro x y u v p q hx
  exact firstDeuringRealChordProductN7 V j l r m factor
    (firstDeuringRealChordLiftN7 (L := L) (B := B) (traceRingCoords V false))
    read p q hx

#print axioms firstDeuringRealChordLocalizedN7
end Q484.Crystal.NeroFirstCopy
