import Q484.Crystal.ExceptionNeroChartActualFaithful
import Q484.Crystal.ExceptionNeroPointUnique
import Q484.Crystal.ExceptionNeroFaithfulUnique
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

theorem chartActualUnique (hW : W = ⟨0,0,0,-1,0⟩) (u : L) (hu : u^2 = -1)
    (j : Over.mk (Spec.algebraMap L W.toAffine.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (formula : let i := exceptionNeroOrigin (traceChartEquiv (traceAffinePoints W.toAffine) j (traceImageComplement j image))
      ∀ {x y u v : L} (p : W.toAffine.Nonsingular x y) (q : W.toAffine.Nonsingular u v),
        x ≠ u → ∀ r : W.toAffine.Nonsingular (W.toAffine.addX x u ((y - v) / (x - u))) (W.toAffine.addY x u y ((y - v) / (x - u))), i (Point.some _ _ r) =
          i (Point.some x y p) * i (Point.some u v q))
    (F : (Over (Spec (.of L)))ᵒᵖ ⥤ ModuleCat.{0} K)
    (x : F.obj (Opposite.op A) ≃ₗ[K] H)
    (primitive : (F.map (MonObj.mul : A ⊗ A ⟶ A).op).hom =
      (F.map (fst A A).op).hom + (F.map (snd A A).op).hom)
    [CharZero K] [Nontrivial H] {D : Type} [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (i : traceEndRing W.toAffine →+* D) (e : (traceEndRing W.toAffine ⊗[ℤ] ℚ) ≃+ D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (dim : Module.finrank ℚ D = 4) :
    ∃! p : Dᵐᵒᵖ →+* Module.End K H, ∃ pt : (T ⟶ A) ≃* Multiplicative W.toAffine.Point,
      Function.Injective p ∧
      (∀ (P : W.toAffine.Point) (hP : P ≠ 0),
        pt (exceptionNeroSpecPoints L W.toAffine.CoordinateRing (traceAffinePoints W.toAffine ⟨P,hP⟩) ≫ j) =
          Multiplicative.ofAdd P) ∧
      ∀ s : traceEndRing W.toAffine, ∃ c : A ⟶ A,
        (∀ q : T ⟶ A, (pt (q ≫ c)).toAdd = s.val (pt q).toAdd) ∧
        specialN7Read F x x c = p (MulOpposite.op (i s)) := by
  obtain ⟨pt,p,hp,coords,read⟩ := chartActualFaithful W hW u hu j image formula F x primitive i e agree dim
  refine ⟨p,⟨pt,hp,coords,read⟩,?_⟩
  rintro q ⟨qt,_,coords',read'⟩
  have eq := traceChartPointUnique W.toAffine j qt pt coords' coords
  subst qt
  exact faithfulUnique F x W.toAffine pt i e agree q p read' read

#print axioms chartActualUnique
end Q484.Crystal.NeroFirstCopy
