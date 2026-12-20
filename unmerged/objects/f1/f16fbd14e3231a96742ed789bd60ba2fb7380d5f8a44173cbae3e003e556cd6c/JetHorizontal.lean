import Q484.CrystalFull.JetFiniteDirection
import Q484.CrystalFull.JetTransportPolynomial

namespace Q484.CrystalFull
open MvPowerSeries
abbrev HorizontalCoordinates (ι : Type*) := (ι × Fin 3) ⊕ Bool
variable {ι σ F : Type*} [Field F] [CharZero F]

/-- The two base slots are u and the reciprocal of the discriminant.
The four polynomials are α, β, A/2 and Aβ/3 on that affine chart. -/
noncomputable def horizontalField
    (α β halfA thirdAβ base : MvPolynomial Bool F) (i : HorizontalCoordinates ι) :
    MvPolynomial (HorizontalCoordinates ι) F :=
  let lift := MvPolynomial.rename (Sum.inr : Bool → HorizontalCoordinates ι) (R := F)
  let X := fun (a : ι) (b : Fin 3) => MvPolynomial.X (R := F) (Sum.inl (a,b) : HorizontalCoordinates ι)
  match i with
  | .inl (a,0) => lift β * X a 1 * X a 2 - 2 * lift β * X a 0 ^ 2 -
      2 * lift α * X a 0 + lift thirdAβ
  | .inl (a,1) => lift β * (6 * X a 0 ^ 2 - lift halfA) * X a 2 -
      (3 * lift α + 3 * lift β * X a 0) * X a 1
  | .inl (a,2) => (lift β * X a 0 - lift α) * X a 2 -
      lift β * X a 1 * MvPolynomial.C (2:F)⁻¹
  | .inr false => 1
  | .inr true => lift base

variable [Fintype ι]
set_option maxHeartbeats 1000000 in
theorem horizontalField_flow (α β halfA thirdAβ base : MvPolynomial Bool F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) F)
    (hu : pderiv none (g (.inr false)) = 1)
    (hw : pderiv none (g (.inr true)) = MvPolynomial.aeval (g ∘ Sum.inr) base)
    (hx : ∀ a, pderiv none (g (.inl (a,0))) =
      MvPolynomial.aeval (g ∘ Sum.inr) β * g (.inl (a,1)) * g (.inl (a,2)) -
      2 * MvPolynomial.aeval (g ∘ Sum.inr) β * g (.inl (a,0)) ^ 2 -
      2 * MvPolynomial.aeval (g ∘ Sum.inr) α * g (.inl (a,0)) +
      MvPolynomial.aeval (g ∘ Sum.inr) thirdAβ)
    (hy : ∀ a, pderiv none (g (.inl (a,1))) =
      MvPolynomial.aeval (g ∘ Sum.inr) β *
      (6 * g (.inl (a,0)) ^ 2 - MvPolynomial.aeval (g ∘ Sum.inr) halfA) * g (.inl (a,2)) -
      (3 * MvPolynomial.aeval (g ∘ Sum.inr) α +
       3 * MvPolynomial.aeval (g ∘ Sum.inr) β * g (.inl (a,0))) * g (.inl (a,1)))
    (hb : ∀ a, pderiv none (g (.inl (a,2))) =
      (MvPolynomial.aeval (g ∘ Sum.inr) β * g (.inl (a,0)) -
       MvPolynomial.aeval (g ∘ Sum.inr) α) * g (.inl (a,2)) -
       MvPolynomial.aeval (g ∘ Sum.inr) β * g (.inl (a,1)) * algebraMap F _ (2:F)⁻¹) :
    ∀ i, pderiv none (g i) = MvPolynomial.aeval g
      (polynomialField (horizontalField α β halfA thirdAβ base) (MvPolynomial.X i)) := by
  intro i
  rw [polynomialField_X]
  rcases i with ⟨a,i⟩ | i
  · fin_cases i <;> simp [horizontalField,hx,hy,hb,MvPolynomial.aeval_rename]
  · cases i <;> simp [horizontalField,hu,hw,MvPolynomial.aeval_rename]

end Q484.CrystalFull
