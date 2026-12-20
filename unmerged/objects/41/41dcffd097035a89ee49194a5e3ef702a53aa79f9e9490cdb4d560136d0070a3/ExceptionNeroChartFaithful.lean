import Q484.Crystal.ExceptionNeroChordFormula
import Q484.Crystal.ExceptionNeroFaithfulRead

import Q484.Crystal.ExceptionNeroSpecialN7Square
import Q484.Crystal.ExceptionNeroSpecialN7Chart
import Q484.Crystal.ExceptionNeroSpecialN7Action
import Q484.Crystal.ExceptionNeroChartRepresentation
open scoped TensorProduct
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

theorem chartFaithful
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : V.Nonsingular x y) (q : V.Nonsingular u v),
        x ≠ u → ∀ r : V.Nonsingular (V.addX x u ((y - v) / (x - u))) (V.addY x u y ((y - v) / (x - u))), i (Point.some _ _ r) =
          i (Point.some x y p) * i (Point.some u v q))
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    [CharZero K] [Nontrivial H] {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (i : traceEndRing V →+* D) (e : (traceEndRing V ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (dim : Module.finrank ℚ D = 4) (w k : D) (hw : w^2 = -3)
    (hk : k^2 = -1) (ha : k*w = -(w*k)) :
    ∃ (pt : (T ⟶ A) ≃* Multiplicative V.Point) (p : Dᵐᵒᵖ →+* Module.End K H),
      Function.Injective p ∧
      (∀ (P : V.Point) (hP : P ≠ 0),
        pt (exceptionNeroSpecPoints L V.CoordinateRing (traceAffinePoints V ⟨P,hP⟩) ≫ j) =
          Multiplicative.ofAdd P) ∧
      ∀ s : traceEndRing V, ∃ c : A ⟶ A,
        (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s)) := by
  letI := specialN7Square A
  letI := specialN7SquareFinite A
  let point := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j
    (traceImageComplement j image))
  have law := @chordOfFormula L (T ⟶ A) _ _ _ V point formula
  let pt := traceCurveChord V j image law
  obtain ⟨p,hp,r⟩ := faithfulRead F x V pt (specialN7ChartUnique V j image law)
    primitive i e agree dim w k hw hk ha
  exact ⟨pt,p,hp,traceCurveChord_apply V j image law,r⟩

#print axioms chartFaithful
end Q484.Crystal.NeroFirstCopy
