import Q484.Crystal.ExceptionNeroSpecialN7ChartHom23
import Q484.Crystal.ExceptionNeroSpecialN7PointExt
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

theorem traceChartIso23
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (W : WeierstrassCurve.Affine L) [W.IsElliptic] [Infinite W.Point]
    {Z : Over (Spec (CommRingCat.of L))} [GrpObj Z] [LocallyOfFiniteType Z.hom]
    [AlgebraicGeometry.IsReduced Z.left] [IsSeparated Z.hom]
    (j₂ : Over.mk (Spec.algebraMap L W.CoordinateRing) ⟶ Z) [IsOpenImmersion j₂.left]
    (image₂ : Set.range j₂.left = {(1 : T ⟶ Z).left (IsLocalRing.closedPoint L)}ᶜ)
    (law₂ : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints W) j₂ (traceImageComplement j₂ image₂))
      ∀ {x y u v : L} (p : W.Nonsingular x y) (q : W.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (b : V.Point ≃+ W.Point)
    (hb : TraceRationalMap b.toAddMonoidHom)
    (hi : TraceRationalMap b.symm.toAddMonoidHom) :
    ∃ n : A ≅ Z, ∀ x : T ⟶ A,
      (traceCurveChord W j₂ image₂ law₂ (x ≫ n.hom)).toAdd =
        b (traceCurveChord V j image law x).toAdd := by
  obtain ⟨f, hf⟩ := traceChartHom23 V j image law W j₂ image₂ law₂
    b.toAddMonoidHom b.injective hb
  obtain ⟨g, hg⟩ := traceChartHom23 W j₂ image₂ law₂ V j image law
    b.symm.toAddMonoidHom b.symm.injective hi
  have front (x : T ⟶ A) :
      (traceCurveChord W j₂ image₂ law₂ (x ≫ f)).toAdd =
        b (traceCurveChord V j image law x).toAdd := hf x
  have back (x : T ⟶ Z) :
      (traceCurveChord V j image law (x ≫ g)).toAdd =
        b.symm (traceCurveChord W j₂ image₂ law₂ x).toAdd := hg x
  have fg : f ≫ g = 𝟙 A := by
    apply specialN7PointExt
    intro x
    rw [← Category.assoc, Category.comp_id]
    apply (traceCurveChord V j image law).injective
    have h := back (x ≫ f)
    rw [front, b.symm_apply_apply] at h
    exact congrArg Multiplicative.ofAdd h
  have gf : g ≫ f = 𝟙 Z := by
    apply specialN7PointExt
    intro x
    rw [← Category.assoc, Category.comp_id]
    apply (traceCurveChord W j₂ image₂ law₂).injective
    have h := front (x ≫ g)
    rw [back, b.apply_symm_apply] at h
    exact congrArg Multiplicative.ofAdd h
  exact ⟨⟨f, g, fg, gf⟩, front⟩

#print axioms traceChartIso23
end Q484.Crystal.NeroFirstCopy
