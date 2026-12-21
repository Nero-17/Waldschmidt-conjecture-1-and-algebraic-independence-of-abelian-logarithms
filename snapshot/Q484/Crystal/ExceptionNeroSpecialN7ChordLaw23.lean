import Q484.Crystal.ExceptionNeroSpecialN7ChartIso23
import Q484.Crystal.Chord
import Q484.Crystal.ExceptionNeroSpecialN7ChordLine23

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceChartChordLaw23
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j
        (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v), x ≠ u →
        ∃ (r s : L) (t : V.Nonsingular r s), chordEquations V x y u v r s ∧
          i (Point.some r s t) = i (Point.some x y p) * i (Point.some u v q)) :
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j
      (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v), x ≠ u →
      i (Point.some x y p + Point.some u v q) =
        i (Point.some x y p) * i (Point.some u v q) := by
  intro i x y u v p q hx
  obtain ⟨r,s,t,h,e⟩ := formula p q hx
  rw [(chord_add_iff p q t hx).mpr h]
  exact e

#print axioms traceChartChordLaw23

theorem traceChartLineLaw23
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (sectionLaw : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j
        (traceImageComplement j image))
      ∀ {x y u v r s : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v)
        (t : V.Nonsingular r s), x ≠ u →
        ∀ m : L, y + m * (u - x) = v → y + m * (r - x) = V.negY r s →
        x + u + r = m^2 + V.a₁*m - V.a₂ →
        i (Point.some r s t) = i (Point.some x y p) * i (Point.some u v q)) :
    let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j
      (traceImageComplement j image))
    ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v), x ≠ u →
      i (Point.some x y p + Point.some u v q) =
        i (Point.some x y p) * i (Point.some u v q) := by
  apply traceChartChordLaw23 V j image
  intro i x y u v p q hx
  obtain ⟨r,s,t,_,h,_,hu,hr,hv,_⟩ := specialChordIntersection23 p q hx
  exact ⟨r,s,t,h,sectionLaw p q t hx ((y-v)/(x-u)) hu hr hv⟩

#print axioms traceChartLineLaw23
end Q484.Crystal.NeroFirstCopy
