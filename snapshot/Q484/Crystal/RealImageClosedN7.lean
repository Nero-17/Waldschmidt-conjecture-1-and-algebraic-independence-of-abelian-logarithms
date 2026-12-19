import Q484.Crystal.RealImageZeroN7
import Q484.Crystal.ExceptionNeroImageClosed

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open Q484.Geometry Q484.Curve WeierstrassCurve.Projective
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L]
    {A D : Over (Spec (CommRingCat.of L))} [GrpObj A]
    [LocallyOfFiniteType A.hom] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem firstDeuringRealImageClosedN7 (j : D ⟶ A) [IsOpenImmersion j.left]
    (W : WeierstrassCurve.Projective L) [W.IsElliptic]
    (rep : (T ⟶ A) → ellipticTriple W)
    (separate : ∀ x y, (rep x).val ≈ (rep y).val → x = y)
    (plus : ∀ x y, (rep (x*y)).val ≈ W.add (rep x).val (rep y).val)
    (chart : ∀ g : T ⟶ A, pointSupport A g ∈ Set.range j.left ↔ (rep g).val 2 ≠ 0) :
    Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ := by
  have unit : tripleToAffine W (rep 1) = 0 := by
    have h := plus 1 1
    rw [_root_.one_mul (1 : T ⟶ A)] at h
    have hp := (ellipticTriple_iff W (rep 1).val).mpr (rep 1).property
    have he : tripleToAffine W (rep 1) =
        tripleToAffine W (rep 1) + tripleToAffine W (rep 1) := by
      change WeierstrassCurve.Projective.Point.toAffine W (rep 1).val = _
      rw [WeierstrassCurve.Projective.Point.toAffine_of_equiv h]
      exact WeierstrassCurve.Projective.Point.toAffine_add hp hp
    exact add_left_cancel ((add_zero _).trans he).symm
  apply traceImageOfClosedPoints j
  intro g
  rw [chart g, firstDeuringRealImageZeroN7 W (rep g), ← unit]
  exact not_congr ⟨fun h => separate g 1 ((tripleToAffine_eq_iff W _ _).mp h),
    fun h => congrArg (fun x => tripleToAffine W (rep x)) h⟩

#print axioms firstDeuringRealImageClosedN7
end Q484.Crystal.NeroFirstCopy
