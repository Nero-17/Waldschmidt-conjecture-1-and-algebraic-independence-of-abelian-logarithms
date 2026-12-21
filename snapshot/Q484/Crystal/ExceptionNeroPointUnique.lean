import Q484.Crystal.ExceptionNeroChartFaithful

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
    (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    {A : Over (Spec (CommRingCat.of L))} [GrpObj A]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceChartPointUnique
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A)
    (pt qt : (T ⟶ A) ≃* Multiplicative V.Point)
    (hp : ∀ (P : V.Point) (hP : P ≠ 0),
      pt (exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hP⟩) ≫ j) =
        Multiplicative.ofAdd P)
    (hq : ∀ (P : V.Point) (hP : P ≠ 0),
      qt (exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hP⟩) ≫ j) =
        Multiplicative.ofAdd P) : pt = qt := by
  apply MulEquiv.ext
  intro x
  obtain ⟨P, hP⟩ := Multiplicative.ofAdd.surjective (pt x)
  by_cases hz : P = 0
  · subst P
    have hx : x = 1 := pt.injective (hP.symm.trans (map_one pt).symm)
    rw [hx, map_one, map_one]
  · have hx := pt.injective ((hp P hz).trans hP)
    rw [← hx, hp P hz, hq P hz]

#print axioms traceChartPointUnique
end Q484.Crystal.NeroFirstCopy
