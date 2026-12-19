import Q484.Crystal.ExceptionNeroChartDomain
import Q484.Crystal.ExceptionNeroReadChart
import Q484.Crystal.ExceptionNeroSourceLift
import Q484.Crystal.ExceptionNeroSourcePair
import Q484.Crystal.ExceptionNeroFractionPair
import Q484.Crystal.ExceptionNeroChordRead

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

theorem traceChartEnd
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (s : traceEndRing V) :
    ∃ F : A ⟶ A, ∀ x : T ⟶ A,
      (traceCurveChord V j image law (x ≫ F)).toAdd =
        s.val (traceCurveChord V j image law x).toAdd := by
  let points := traceCurveChord V j image law
  have read := traceReadChart V j points (traceCurveChord_apply V j image law)
  refine traceSchemeEnd A points ?_ s
  intro P Q U hu hQ hy
  obtain ⟨D,hd,hr,hm⟩ := traceSchemeChartDomain A points j image U hu
  let B := Over.mk (D.ι ≫ A.hom)
  let i : B ⟶ A := Over.homMk D.ι rfl
  let a := sourceLift j i hr
  let t := fun p : fieldSource L ⟶ B => (points (p ≫ i)).toAdd
  have src (p : fieldSource L ⟶ B) (b : Bool) :
      ((Scheme.ΓSpecIso (.of V.CoordinateRing)).inv ≫ (p.left ≫ a.left).appTop ≫
        (Scheme.ΓSpecIso (.of L)).hom) (traceRingCoords V b) = affineCoords V (t p) b := by
    have r := (read (p ≫ a)).2 b
    rw [Category.assoc p a j, show a ≫ j = i from sourceLift_fac j i hr] at r
    exact r
  obtain ⟨S,hS⟩ := exceptionNeroSourcePair B V t a.left
    (fun p => ⟨src p false, src p true⟩)
  haveI : LocallyOfFiniteType B.hom :=
    show LocallyOfFiniteType (D.ι ≫ A.hom) from inferInstance
  haveI : AlgebraicGeometry.IsReduced B.left :=
    show AlgebraicGeometry.IsReduced D.toScheme from inferInstance
  obtain ⟨f,hf⟩ := exceptionNeroFractionPair B V t S hS P Q
    (fun p => hQ _ (hm p)) (fun p => hy _ (hm p))
  refine ⟨D,hd,f ≫ j,fun p => ⟨hm p, ?_⟩⟩
  intro y ny val
  rw [← Category.assoc]
  have h := read (p ≫ f)
  apply affineCoords_inj V h.1 ny
  funext b
  exact (h.2 b).symm.trans ((hf p b).trans (val b))

#print axioms traceChartEnd
end Q484.Crystal.NeroFirstCopy
