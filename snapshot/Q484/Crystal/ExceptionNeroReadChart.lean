import Q484.Crystal.ExceptionNeroSpecRead
import Q484.Crystal.ExceptionNeroReadCoords
import Q484.Crystal.ExceptionNeroCurveChart

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L]
    (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    {A : Over (Spec (.of L))} [GrpObj A]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceReadChart
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A)
    (points : (T ⟶ A) ≃* Multiplicative V.Point)
    (hp : ∀ (x : V.Point) (hx : x ≠ 0),
      points (exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨x,hx⟩) ≫ j) =
        Multiplicative.ofAdd x)
    (p : T ⟶ Over.mk (Spec.algebraMap L V.CoordinateRing)) :
    (points (p ≫ j)).toAdd ≠ 0 ∧
    ∀ b, ((Scheme.ΓSpecIso (.of V.CoordinateRing)).inv ≫ p.left.appTop ≫
      (Scheme.ΓSpecIso (.of L)).hom) (traceRingCoords V b) =
      affineCoords V (points (p ≫ j)).toAdd b := by
  obtain ⟨f,rfl⟩ := (exceptionNeroSpecPoints L V.CoordinateRing).surjective p
  obtain ⟨⟨x,hx⟩,rfl⟩ := (traceAffinePoints V).surjective f
  rw [hp x hx]
  refine ⟨hx, fun b => ?_⟩
  rw [← exceptionNeroSpecRead, Equiv.symm_apply_apply]
  exact congrFun (traceAffinePoints_coords V ⟨x,hx⟩) b

#print axioms traceReadChart
end Q484.Crystal.NeroFirstCopy
