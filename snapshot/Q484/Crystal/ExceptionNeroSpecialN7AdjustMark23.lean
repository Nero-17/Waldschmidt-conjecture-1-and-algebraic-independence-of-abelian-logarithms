import Q484.Crystal.ExceptionNeroSpecialN7MarkedSquare

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Crystal.NeroFirstCopy
variable {L : Type} [Field L] [IsAlgClosed L] [DecidableEq L] [Infinite L]
local notation "U" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7AdjustMark23
    {Z Y : Over (Spec (.of L))} [GrpObj Y] [LocallyOfFiniteType Y.hom]
    [AlgebraicGeometry.IsReduced Y.left] [IsSeparated Y.hom]
    (n₀ : Z ≅ Y) (V : WeierstrassCurve.Affine L) [V.IsElliptic]
    (pt : (U ⟶ Y) ≃* Multiplicative V.Point)
    (geo : ∀ r : traceEndRing V, ∃ c : Y ⟶ Y,
      ∀ P : U ⟶ Y, (pt (P ≫ c)).toAdd = r.val (pt P).toAdd)
    (r s : traceEndRing V)
    (sr : ∀ x, s.val (r.val x) = x) (rs : ∀ x, r.val (s.val x) = x)
    (mark : (U ⟶ Z) → V.Point)
    (read : ∀ P, r.val (pt (P ≫ n₀.hom)).toAdd = mark P) :
    ∃ n : Z ≅ Y, ∀ P : U ⟶ Z, (pt (P ≫ n.hom)).toAdd = mark P := by
  obtain ⟨c, hc⟩ := geo r
  obtain ⟨d, hd⟩ := geo s
  have cd : c ≫ d = 𝟙 Y := by
    apply specialN7PointExt
    intro P
    rw [← Category.assoc, Category.comp_id]
    apply pt.injective
    have h := hd (P ≫ c)
    rw [hc, sr] at h
    exact congrArg Multiplicative.ofAdd h
  have dc : d ≫ c = 𝟙 Y := by
    apply specialN7PointExt
    intro P
    rw [← Category.assoc, Category.comp_id]
    apply pt.injective
    have h := hc (P ≫ d)
    rw [hd, rs] at h
    exact congrArg Multiplicative.ofAdd h
  let e : Y ≅ Y := ⟨c, d, cd, dc⟩
  refine ⟨n₀.trans e, ?_⟩
  intro P
  change (pt (P ≫ n₀.hom ≫ c)).toAdd = mark P
  rw [← Category.assoc]
  exact (hc (P ≫ n₀.hom)).trans (read P)

#print axioms specialN7AdjustMark23
end Q484.Crystal.NeroFirstCopy
