import Q484.Crystal.ExceptionNeroSpecialN7ChartAct

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2900000
variable {L K H : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  [Field K] [AddCommGroup H] [Module K H]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem specialN7SourceRead
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    (action : traceEndRing V →+ Module.End K H)
    (liftEnd : traceEndRing V → (A ⟶ A))
    (hp : ∀ s : traceEndRing V, ∀ q : T ⟶ A,
      (traceCurveChord V j image law (q ≫ liftEnd s)).toAdd =
        s.val (traceCurveChord V j image law q).toAdd)
    (compare : ∀ s, specialN7Read F x x (liftEnd s) = action s) :
    ∃ geom : traceEndRing V →+ Module.End K H, geom = action ∧
    ∀ s : traceEndRing V, ∀ a : A ⟶ A,
      (∀ q : T ⟶ A, (traceCurveChord V j image law (q ≫ a)).toAdd =
        s.val (traceCurveChord V j image law q).toAdd) →
      specialN7Read F x x a = action s := by
  obtain ⟨geom,hgeom⟩ := specialN7ChartAct V j image law F x primitive
  have he : geom = action := by
    apply AddMonoidHom.ext
    intro s
    exact (hgeom s (liftEnd s) (hp s)).symm.trans (compare s)
  refine ⟨geom, he, ?_⟩
  intro s a ha
  exact (hgeom s a ha).trans (DFunLike.congr_fun he s)

theorem specialN7SourceAct
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (law : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → i (Point.some x y p + Point.some u v q) =
          i (Point.some x y p) * i (Point.some u v q))
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    (action : traceEndRing V →+ Module.End K H)
    (liftEnd : traceEndRing V → (A ⟶ A))
    (hp : ∀ s : traceEndRing V, ∀ q : T ⟶ A,
      (traceCurveChord V j image law (q ≫ liftEnd s)).toAdd =
        s.val (traceCurveChord V j image law q).toAdd)
    (compare : ∀ s, specialN7Read F x x (liftEnd s) = action s) :
    ∀ s : traceEndRing V, ∀ a : A ⟶ A,
      (∀ q : T ⟶ A, (traceCurveChord V j image law (q ≫ a)).toAdd =
        s.val (traceCurveChord V j image law q).toAdd) →
      specialN7Read F x x a = action s := by
  obtain ⟨_, _, act⟩ := specialN7SourceRead V j image law F x primitive action liftEnd hp compare
  exact act

#print axioms specialN7SourceRead
#print axioms specialN7SourceAct
end Q484.Crystal.NeroFirstCopy