import Q484.Crystal.ExceptionNeroSpecialN7ChartHom23

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option backward.isDefEq.respectTransparency false
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem traceOpenCoords23
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (x : T ⟶ A) (y : V.Point) :
    (traceCurveChord V j image law x).toAdd = y ↔
      (x = 1 ∧ y = 0) ∨
      (y ≠ 0 ∧ ∃ p : T ⟶ Over.mk (Spec.algebraMap L V.CoordinateRing),
        p ≫ j = x ∧ ∀ b, ((Scheme.ΓSpecIso (.of V.CoordinateRing)).inv ≫
          p.left.appTop ≫ (Scheme.ΓSpecIso (.of L)).hom) (traceRingCoords V b) =
            affineCoords V y b) := by
  let points := traceCurveChord V j image law
  have read := traceReadChart V j points (traceCurveChord_apply V j image law)
  constructor
  · intro h
    change (points x).toAdd = y at h
    by_cases hy : y = 0
    · refine Or.inl ⟨points.injective ?_, hy⟩
      rw [map_one]
      exact congrArg Multiplicative.ofAdd (h.trans hy)
    · let p := exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨y,hy⟩)
      have e : p ≫ j = x := by
        apply points.injective
        exact (traceCurveChord_apply V j image law y hy).trans
          (congrArg Multiplicative.ofAdd h.symm)
      refine Or.inr ⟨hy,p,e,fun b => ?_⟩
      exact ((read p).2 b).trans (by rw [e,h])
  · rintro (⟨rfl,rfl⟩ | ⟨hy,p,rfl,hp⟩)
    · exact congrArg Multiplicative.toAdd (map_one points)
    · apply affineCoords_inj V (read p).1 hy
      funext b
      exact ((read p).2 b).symm.trans (hp b)

#print axioms traceOpenCoords23
end Q484.Crystal.NeroFirstCopy
