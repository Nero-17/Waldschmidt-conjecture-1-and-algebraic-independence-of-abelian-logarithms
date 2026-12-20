import Q484.Crystal.ExceptionNeroFixedUniqueWitness
import Q484.MixedSlots.ThreeGridFixedDataN6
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
theorem fixedUniqueSupply {m : ℕ} {F : Type} [Field F] [NumberField F] [Algebra F ℂ]
    {L₀ : Type} [Field L₀] [CharZero L₀] [IsAlgClosed L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ]
    {base : ((Fin m) ⊕ ((Fin m) × Fin 4)) → AbelianVariety F} {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : ((Fin m) ⊕ ((Fin m) × Fin 4)) → F} (g₃ : ((Fin m) ⊕ ((Fin m) × Fin 4)) → F)
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    (reference : ∀ r, CurveBetti (markedShort (g₂ r) (g₃ r)) L₀)
    (proj : ∀ r, ℂ →+ (markedShort (algebraMap F ℂ (g₂ r)) (algebraMap F ℂ (g₃ r))).Point)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ a, (data r).Λ a = z)
    (onto : ∀ r, Function.Surjective (proj r))
    {auxProp : ((Fin m) ⊕ ((Fin m) × Fin 4)) → Prop} (arch : ∀ r, 0 < ((data r).periods.a / (data r).periods.b).im ∧
      (data r).X = FW.wp (data r).periods ∧
      (∀ z, (data r).S z ≠ 0 → HasDerivAt (data r).ζ (-(data r).X z) z) ∧ auxProp r)
    (vc : ∀ l : Fin m × Fin 4, Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ))
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z)))
    {K : Type} [Field K] (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (Ω₀ : Matrix (Fin 2) (Fin 2) ℂ) (σ : F →+* K)
    (supply : let B := Classical.choose (fixedUniqueMarked (I := Fin m) g₃ data reference proj ker onto arch vc A uniform)
      ∀ (R : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ),
        (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) →
        (∀ l : Fin m × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
          (data (.inl l.1)).Λ (x,y) = (data (.inr l)).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) →
        firstFixedDataN6 V τΩ
          (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
          Ω₀ A B σ) :
    let B₀ := Classical.choose (fixedUniqueMarked (I := Fin m) g₃ data reference proj ker onto arch vc A uniform)
    firstFixedWindows V τΩ
      (fun l => !![(data (.inr l)).Λ (1,0),(data (.inr l)).Λ (0,1);(data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)])
      Ω₀ A B₀ σ := by
  obtain ⟨R₀,sc₀,per₀,_⟩ := fixedUniqueWitness (I := Fin m) g₃ data reference proj ker onto arch vc A uniform
  exact firstFixedFromDataN6 V τΩ _ Ω₀ A _ σ (supply R₀ sc₀ per₀)

#print axioms fixedUniqueSupply
end Q484.Crystal.NeroFirstCopy

