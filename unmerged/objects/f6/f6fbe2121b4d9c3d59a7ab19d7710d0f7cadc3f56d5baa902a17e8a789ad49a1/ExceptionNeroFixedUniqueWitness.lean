import Q484.Crystal.ExceptionNeroFixedUniqueMarked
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
theorem fixedUniqueWitness {F I : Type} [Field F] [NumberField F] [Algebra F ℂ]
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
    : let B₀ := Classical.choose (fixedUniqueMarked (I := I) g₃ data reference proj ker onto arch vc A uniform)
      ∃ R₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ,
        (∀ l, (R₀ l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B₀ l) ∧
        (∀ l : I × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
          (data (.inl l.1)).Λ (x,y) = (data (.inr l)).Λ (R₀ l 0 0*x + R₀ l 0 1*y,R₀ l 1 0*x + R₀ l 1 1*y)) ∧
        ∀ (R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
          (B : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ),
          (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) →
          (∀ l : I × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
            (data (.inl l.1)).Λ (x,y) = (data (.inr l)).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)) →
          R = R₀ ∧ B = B₀ := by
  let h := fixedUniqueMarked (I := I) g₃ data reference proj ker onto arch vc A uniform
  let B₀ := Classical.choose h
  have eqv := Classical.choose_spec h
  have uniq := (eqv (fun B => B = B₀)).mp rfl
  have existsR := (eqv (fun B => ∃ R : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ,
      (∀ l, (R l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B l) ∧
      (∀ l : I × Fin 4, ∀ x y : ℤ, algebraMap F ℂ ((firstQuotientScale l.2 : F)*A l 0 0) *
        (data (.inl l.1)).Λ (x,y) = (data (.inr l)).Λ (R l 0 0*x + R l 0 1*y,R l 1 0*x + R l 1 1*y)))).mpr
    (fun R B sc per => ⟨R,sc,per⟩)
  obtain ⟨R₀,sc₀,per₀⟩ := existsR
  refine ⟨R₀,sc₀,per₀,?_⟩
  intro R B sc per
  refine ⟨?_,uniq R B sc per⟩
  funext l
  have he := (sc l).trans ((congrArg (fun C : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ =>
    (firstQuotientScale l.2 : ℚ) • C l) (uniq R B sc per)).trans (sc₀ l).symm)
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ => M i j) he
  change (R l i j : ℚ) = (R₀ l i j : ℚ) at hij
  exact_mod_cast hij

#print axioms fixedUniqueWitness
end Q484.Crystal.NeroFirstCopy
