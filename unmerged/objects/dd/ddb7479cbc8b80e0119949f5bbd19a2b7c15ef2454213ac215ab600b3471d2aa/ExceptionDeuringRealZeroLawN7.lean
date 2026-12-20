import Q484.Crystal.ExceptionNeroCurveChord
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry WeierstrassCurve.Affine
namespace Q484.Crystal.NeroFirstCopy
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 10000
variable {L : Type} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (V : WeierstrassCurve.Affine L) [V.IsElliptic] [Infinite V.Point]
  {A : Over (Spec (CommRingCat.of L))} [GrpObj A] [LocallyOfFiniteType A.hom]
local notation "T" => 𝟙_ (Over (Spec (CommRingCat.of L)))

def firstDeuringOriginN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ) :
    V.Point → (T ⟶ A) :=
  exceptionNeroOrigin (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))

theorem firstDeuringRealZeroLawN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (P : V.Point) :
    let i := firstDeuringOriginN7 V j image
    i (0 + P) = i 0 * i P ∧ i (P + 0) = i P * i 0 := by
  intro i
  have h : i 0 = 1 := exceptionNeroOrigin_zero (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
  constructor <;> rw [h] <;> simp

theorem firstDeuringRealInverseLawN7
    (j : Over.mk (Spec.algebraMap L V.CoordinateRing) ⟶ A) [IsOpenImmersion j.left]
    (image : Set.range j.left = {(1 : T ⟶ A).left (IsLocalRing.closedPoint L)}ᶜ)
    (P Q : V.Point) :
    let i := firstDeuringOriginN7 V j image
    i (P + Q) = i P * i Q →
    i (-P + (P + Q)) = i (-P) * i (P + Q) →
    i (-P + P) = i (-P) * i P ∧ i (P + -P) = i P * i (-P) := by
  intro i forward back
  have hz : i 0 = 1 := exceptionNeroOrigin_zero (traceChartEquiv (traceAffinePoints V) j (traceImageComplement j image))
  rw [neg_add_cancel_left, forward, ← _root_.mul_assoc] at back
  have h : i (-P) * i P = 1 :=
    _root_.mul_right_cancel (back.symm.trans (_root_.one_mul (i Q)).symm)
  constructor
  · rw [neg_add_cancel, hz, h]
  · rw [add_neg_cancel, hz, mul_eq_one_comm.mp h]
#print axioms firstDeuringRealZeroLawN7
#print axioms firstDeuringRealInverseLawN7
end
end Q484.Crystal.NeroFirstCopy
