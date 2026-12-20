import Q484.MixedSlots.ThreeGridProductBudgetN6
namespace Q484.ChartPhysical
open Q484.Readout Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 3000000
theorem threeGridTruncBudgetN6 {I Vars ι K F : Type} [Fintype I] [Fintype Vars] [Fintype ι]
    [Field K] [Field F] [Algebra K F] {n B R : ℕ}
    (τ : F →+* ℂ) (x : Vars → ℤ) (A d Q : I → ℕ)
    (W : I → Fin n → ι × Fin 3 → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (q : I → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (c : I → (Fin n → ℕ) → F)
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ (2:ℝ)^B)
    {L M : I → ℝ} (hL : ∀ t, 0 ≤ L t)
    (hW : ∀ t i j, simplexMass (MvPolynomial.map (τ.comp (algebraMap K F)) (W t i j)) ≤ L t)
    (hd : ∀ t i j, (W t i j).totalDegree ≤ d t)
    (hq : ∀ t, simplexMass (MvPolynomial.map (τ.comp (algebraMap K F)) (q t)) ≤ M t)
    (hQ : ∀ t, (q t).totalDegree ≤ Q t) :
    let D := fun t => Q t + A t*d t
    let mass := fun t => ((D t+1:ℕ) : ℝ)^Fintype.card (ι × Fin 3) *
      (((1 + (n:ℝ) * (Fintype.card (Vars ⊕ (ι × Fin 3)) * L t * ((Q t:ℝ) + d t)))^(A t) * M t) *
        ((2:ℝ)^B)^(D t)) * ((2:ℝ)^R)^(D t)
    let P := ∏ t, ∑ a ∈ discIndices n (A t), C (c t a) *
      threeGridManySpecializeN6 F x (nodeDerivativePolynomial (zeroWordD (threeGridField (W t))) (q t) a)
    P.totalDegree ≤ ∑ t, D t ∧
    (∑ j ∈ P.support, ‖τ (P.coeff j)‖) * ((2:ℝ)^R)^(∑ t, D t) ≤
      ∏ t, ∑ a ∈ discIndices n (A t), ‖τ (c t a)‖ * mass t := by
  intro D mass P
  exact threeGridProductBudgetN6 τ (fun t => discIndices n (A t))
    (fun t a => threeGridManySpecializeN6 F x
      (nodeDerivativePolynomial (zeroWordD (threeGridField (W t))) (q t) a))
    c D ((2:ℝ)^R) (by positivity) mass (fun t a ha =>
      threeGridDerivativeBudgetN6 (R := R) τ x (W t) (q t) a ha hx (hL t)
        (hW t) (hd t) (hq t) (hQ t))
#print axioms threeGridTruncBudgetN6
end Q484.ChartPhysical
