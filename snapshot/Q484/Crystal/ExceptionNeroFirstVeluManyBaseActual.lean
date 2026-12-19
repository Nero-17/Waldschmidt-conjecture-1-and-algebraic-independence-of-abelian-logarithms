import Q484.Crystal.ExceptionNeroFirstVeluManyBase
import Q484.Crystal.ExceptionNeroFirstManyAtThreeFunctor
import Q484.MixedSlots.FirstPeriodVeluDF

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open WeierstrassCurve WeierstrassCurve.Affine Q484.CrystalFull Q484.Spectral Q484.OneEquation
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 7000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

theorem firstVeluManyBaseActual {F I : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Countable I] {L₀ : Type} [Field L₀] [CharZero L₀] [IsAlgClosed L₀]
    [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ]
    {base : I ⊕ (I × Fin 4) → AbelianVariety F}
    {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : I ⊕ (I × Fin 4) → F} (g₃ : I ⊕ (I × Fin 4) → F)
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    (proj : ∀ r, ℂ →+ (markedShort (algebraMap F ℂ (g₂ r)) (algebraMap F ℂ (g₃ r))).Point)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ v, (data r).Λ v = z)
    (onto : ∀ r, Function.Surjective (proj r))
    (vc : ∀ l : I × Fin 4, Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ))
    (dualC : ∀ l : I × Fin 4, Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ))
    (degree : ∀ l z, dualC l (vc l z) = firstDenominator l.2 ^ 2 • z)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z))) :
    let a := fun l : I × Fin 4 => algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)
    ∃ b : ∀ l : I × Fin 4, (base (.inl l.1)).pointsOver ℂ →+ (base (.inr l)).pointsOver ℂ,
      (∀ l z, b l ((data (.inl l.1)).projC z) = (data (.inr l)).projC (a l*z)) ∧
      (∀ l, a l ≠ 0) ∧ (∃ q : ℂ, ∀ l, b l ((data (.inl l.1)).projC q) ≠ 0) ∧
      ∃ e : ∀ l, (b l).ker ≃+ (vc l).ker, ∀ l (x : (b l).ker) z,
        (data (.inl l.1)).projC z = x.val →
        markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inl l.1)) (g₃ (.inl l.1)))
          (e l x).val = proj (.inl l.1) z := by
  intro a
  exact firstVeluManyBase (I := I) (base := base)
    (P := fun r => (markedShort (algebraMap F ℂ (g₂ r)) (algebraMap F ℂ (g₃ r))).Point)
    (U := fun r => Point (((markedShort (g₂ r) (g₃ r)).baseChange L₀).baseChange ℂ))
    data proj ker onto (fun r => markedTransport (markedComplexCurve (F:=L₀) (g₂ r) (g₃ r)))
    vc dualC degree a uniform

#print axioms firstVeluManyBaseActual
end Q484.Crystal.NeroFirstCopy
