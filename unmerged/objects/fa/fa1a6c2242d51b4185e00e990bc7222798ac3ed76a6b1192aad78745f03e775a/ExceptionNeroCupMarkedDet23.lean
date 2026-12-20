import Q484.Crystal.ExceptionNeroCupFamily23
import Q484.Crystal.ExceptionNeroFirstManyAtThreeData
import Q484.Crystal.ExceptionNeroFirstPeriodScaledInput
open Filter Topology Q484.Height.MarkedProjectionData
open CategoryTheory.MonoidalCategory
open IsLocalRing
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
set_option Elab.async false
universe u₁ v₁
theorem cupMarkedDet23 {m : ℕ} {F : Type} [Field F] [NumberField F] [Algebra F ℂ]
    {L₀ : Type} [Field L₀] [CharZero L₀] [Algebra.IsAlgebraic ℚ L₀] [IsAlgClosed L₀] [Algebra F L₀] [DecidableEq L₀] [Algebra L₀ ℂ] [IsScalarTower F L₀ ℂ] 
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
    (u : ∀ l : Fin m × Fin 4, Point ((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀) →+ Point ((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀))
    (vc : ∀ l : Fin m × Fin 4, Point (((markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))).baseChange L₀).baseChange ℂ) →+
      Point (((markedShort (g₂ (.inr l)) (g₃ (.inr l))).baseChange L₀).baseChange ℂ))
    (compat : ∀ l x, complexPointEmbedding (markedShort (g₂ (.inr l)) (g₃ (.inr l))) L₀ (u l x) =
      vc l (complexPointEmbedding (markedShort (g₂ (.inl l.1)) (g₃ (.inl l.1))) L₀ x))
    (degree : ∀ l, Nat.card (u l).ker = firstQuotientScale l.2 ^ 2)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (uniform : ∀ l z, vc l ((markedTransport (markedComplexCurve (F:=L₀)
        (g₂ (.inl l.1)) (g₃ (.inl l.1)))).symm (proj (.inl l.1) z)) =
      (markedTransport (markedComplexCurve (F:=L₀) (g₂ (.inr l)) (g₃ (.inr l)))).symm
        (proj (.inr l) (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z)))
    (zeroEntry : ∀ l, A l 0 1 = 0)
    (vector : ∀ l : Fin m × Fin 4, (extn (.inl l.1)).ambientPoints ℂ →+ (extn (.inr l)).ambientPoints ℂ)
    (localMap : Fin m × Fin 4 → ℂ × ℂ → ℂ × ℂ)
    (origin : ∀ l, localMap l 0 = 0)
    (diff : ∀ l, HasFDerivAt (localMap l)
      (firstPeriodVeluDF (A l) (firstQuotientScale l.2)).toContinuousLinearMap 0)
    (identity : ∀ l, ∀ᶠ z in 𝓝 (0 : ℂ × ℂ),
      (data (.inr l)).expV (localMap l z) = vector l ((data (.inl l.1)).expV z))
    : ∀ l, (A l).det = 1 := by
  obtain ⟨bet,out,hi,hi',orient,orient',lat,lat',source,targetExp,expon,expon',det,det',_,_⟩ :=
    firstTowerFamily (I := Fin m) g₃ data reference proj ker onto arch
  have hd : τΩ ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have unif : ∀ l : Fin m × Fin 4, ∀ z, vc l ((bet l.1).exp z) =
      (out l).exp (algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0)*z) := by
    intro l z
    rw [expon,expon']
    exact uniform l z
  obtain ⟨R,B,scale,lift⟩ := firstPeriodScaledInput bet out vc A unif
  have per := fun l : Fin m × Fin 4 =>
    firstVeluLocal (data (.inl l.1)) (data (.inr l)) (vector l)
      (firstPeriodVeluDF (A l) (firstQuotientScale l.2)) (localMap l) (origin l) (diff l) (identity l)
  obtain ⟨col₀,col₁⟩ := firstPeriodVeluDFColumns A zeroEntry
  exact cupFamily23 (m := m) (F := F) (Y := fun i => markedShort (g₂ (.inl i)) (g₃ (.inl i)))
    (Z := fun l => markedShort (g₂ (.inr l)) (g₃ (.inr l)))
    τΩ hd bet out (fun i => (data (.inl i)).quasi) (fun l => (data (.inr l)).quasi)
    u vc compat degree orient orient' det det' A B R scale unif lift zeroEntry
    (fun i => (extn (.inl i)).ambientPoints ℂ) (fun l => (extn (.inr l)).ambientPoints ℂ)
    (fun i => (data (.inl i)).expV) (fun l => (data (.inr l)).expV)
    (fun l => firstPeriodVeluDF (A l) (firstQuotientScale l.2)) per col₀ col₁ source targetExp

#print axioms cupMarkedDet23
end Q484.Crystal.NeroFirstCopy
