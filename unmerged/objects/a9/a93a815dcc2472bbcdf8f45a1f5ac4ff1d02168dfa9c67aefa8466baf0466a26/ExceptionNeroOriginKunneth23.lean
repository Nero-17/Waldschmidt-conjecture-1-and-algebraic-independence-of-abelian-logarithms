import Q484.Crystal.ExceptionNeroDim23
import Q484.Crystal.ExceptionNeroSpecialN7Kunneth
import Q484.Crystal.ExceptionNeroImageClosed
import Q484.Crystal.ExceptionNeroChartActualUnique
import Q484.Crystal.ExceptionNeroOriginOpen
import Q484.Crystal.ExceptionNeroSpecFormula
open Q484.Curve
open scoped TensorProduct
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open WeierstrassCurve.Affine Q484.Geometry
namespace Q484.Crystal.NeroFirstCopy
set_option maxHeartbeats 2900000
variable {L K H : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  [Field K] [AddCommGroup H] [Module K H]
  [CharP L 3] (W : WeierstrassCurve L) [W.IsElliptic] [Infinite W.toAffine.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
  [AlgebraicGeometry.IsReduced A.left] [IsSeparated A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

theorem chartOriginKunneth23 (hW : W = ⟨0,0,0,-1,0⟩) (u : L) (hu : u^2 = -1)
    (j : Over.mk (Spec.algebraMap L W.toAffine.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : ∀ g : T ⟶ A, pointSupport A g ∈ Set.range j.left ↔ g ≠ 1)
    (formula : ∀ {x y u v : L} (p : W.toAffine.Nonsingular x y) (q : W.toAffine.Nonsingular u v),
      x ≠ u → ∀ r : W.toAffine.Nonsingular (W.toAffine.addX x u ((y - v) / (x - u)))
        (W.toAffine.addY x u y ((y - v) / (x - u))),
      traceSpecSome W.toAffine (j) r =
        traceSpecSome W.toAffine (j) p *
        traceSpecSome W.toAffine (j) q)
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (point : Subsingleton (F.obj (Opposite.op (𝟙_ (Over (Spec (.of L)))))))
    (span : LinearMap.range (F.map (fst A A).op).hom ⊔
      LinearMap.range (F.map (snd A A).op).hom = ⊤)
    [CharZero K] [Nontrivial H] {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (i : traceEndRing W.toAffine →+* D) (e : (traceEndRing W.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    [Nontrivial D] (upper : Module.finrank ℚ D ≤ 4) :
    ∃! p : Dᵐᵒᵖ →+* Module.End K H, ∃ pt : (T ⟶ A) ≃* Multiplicative W.toAffine.Point,
      Function.Injective p ∧
      (∀ (P : W.toAffine.Point) (hP : P ≠ 0),
        pt (exceptionNeroSpecPoints L W.toAffine.CoordinateRing (traceAffinePoints W.toAffine ⟨P,hP⟩) ≫ j) =
          Multiplicative.ofAdd P) ∧
      ∀ s : traceEndRing W.toAffine, ∃ c : A ⟶ A,
        (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s)) := by
  exact chartActualUnique W hW u hu (j)
    (traceImageOfClosedPoints j image)
    (traceSpecFormula W.toAffine (j)
      (traceImageOfClosedPoints j image) formula) F x (specialN7Kunneth F (A := A) point span) i e agree (actualDim23 W hW u hu i upper)

#print axioms chartOriginKunneth23
end Q484.Crystal.NeroFirstCopy

