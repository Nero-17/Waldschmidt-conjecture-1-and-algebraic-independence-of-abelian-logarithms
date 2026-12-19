import Q484.Crystal.ExceptionNeroSpecialN7SourceRead
import Q484.Crystal.ExceptionNeroFaithfulRead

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

open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

theorem specialN7Restriction [CharZero K] [Nontrivial H]
    {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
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
    (i : traceEndRing V →+* D) (e : (traceEndRing V ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (dim : Module.finrank ℚ D = 4) (w u : D) (hw : w^2 = -3)
    (hu : u^2 = -1) (ha : u*w = -(w*u)) :
    ∃ p : Dᵐᵒᵖ →+* Module.End K H, Function.Injective p ∧
      ∃ action : traceEndRing V →+ Module.End K H,
        (∀ s, action s = p (MulOpposite.op (i s))) ∧
        ∀ s : traceEndRing V, ∀ a : A ⟶ A,
          (∀ q : T ⟶ A, (traceCurveChord V j image law (q ≫ a)).toAdd =
            s.val (traceCurveChord V j image law q).toAdd) →
          specialN7Read F x x a = action s := by
  letI := specialN7Square A
  letI := specialN7SquareFinite A
  obtain ⟨p,hp,read⟩ := faithfulRead F x V (traceCurveChord V j image law)
    (specialN7ChartUnique V j image law) primitive i e agree dim w u hw hu ha
  obtain ⟨action,act⟩ := specialN7ChartAct V j image law F x primitive
  refine ⟨p,hp,action,?_,act⟩
  intro s
  obtain ⟨a,values,haction⟩ := read s
  exact (act s a values).symm.trans haction

#print axioms specialN7Restriction
end Q484.Crystal.NeroFirstCopy