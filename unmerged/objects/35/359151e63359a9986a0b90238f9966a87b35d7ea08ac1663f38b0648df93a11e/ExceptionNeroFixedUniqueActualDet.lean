import Q484.Crystal.ExceptionNeroFixedUniqueBdetApply
import Q484.Crystal.ExceptionNeroFixedUniqueNonzero
import Q484.Crystal.ExceptionNeroFixedUniqueWitness
import Q484.Crystal.ExceptionNeroFixedUniqueBdet
open scoped PeriodPair

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

set_option maxRecDepth 10000
open WeierstrassCurve.Affine


open TensorProduct Module MulOpposite Q484.CrystalFull Q484.Spectral Q484.OneEquation
set_option maxHeartbeats 7000000
local notation "τΩ" => (2 * Real.pi * Complex.I : ℂ)
open WeierstrassCurve
set_option backward.isDefEq.respectTransparency true
theorem fixedUniqueActualDet {F I : Type} [Field F] [NumberField F] [Algebra F ℂ]
    {L₀ : Type} [Field L₀] [CharZero L₀] [IsAlgClosed L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ]
    {base : ((I) ⊕ ((I) × Fin 4)) → AbelianVariety F} {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : ((I) ⊕ ((I) × Fin 4)) → F} (g₃ : ((I) ⊕ ((I) × Fin 4)) → F)
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    (reference : ∀ r, CurveBetti (markedShort (g₂ r) (g₃ r)) L₀)
    (proj : ∀ r, ℂ →+ (markedShort (algebraMap F ℂ (g₂ r)) (algebraMap F ℂ (g₃ r))).Point)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ a, (data r).Λ a = z)
    (onto : ∀ r, Function.Surjective (proj r))
    {auxProp : ((I) ⊕ ((I) × Fin 4)) → Prop} (arch : ∀ r, 0 < ((data r).periods.a / (data r).periods.b).im ∧
      (data r).X = FW.wp (data r).periods ∧
      (∀ z, (data r).S z ≠ 0 → HasDerivAt (data r).ζ (-(data r).X z) z) ∧ auxProp r)
    (vc : ∀ l : I × Fin 4, Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ))
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z)))
    (dualC : ∀ l : I × Fin 4, Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ))
    (degree : ∀ l z, dualC l (vc l z) = firstDenominator l.2 ^ 2 • z)
    : let B₀ := Classical.choose (fixedUniqueMarked (I := I) g₃ data reference proj ker onto arch vc A uniform)
      ∀ l, (B₀ l).det ≠ 0 := by
  refine fixedUniqueBdetApply (I := I) g₃ data reference proj ker onto arch vc A uniform ?_
  intro l
  exact fixedUniqueNonzero l.2 (firstQuotientScale l.2 : F) (A l 0 0)
    (data (.inl l.1)).Λ (proj (.inl l.1)) (proj (.inr l))
    (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm
    (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
    (vc l) (dualC l) (ker (.inl l.1)) (degree l) (uniform l)

#print axioms fixedUniqueActualDet
end Q484.Crystal.NeroFirstCopy
