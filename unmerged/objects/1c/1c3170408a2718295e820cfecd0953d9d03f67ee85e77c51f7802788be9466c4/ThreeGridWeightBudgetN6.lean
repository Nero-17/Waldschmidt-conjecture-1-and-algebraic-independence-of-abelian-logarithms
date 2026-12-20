import Q484.MixedSlots.ThreeGridTruncBudgetN6
namespace Q484.ChartPhysical
open Q484.Readout Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 3000000
theorem threeGridWeightBudgetN6 {I Vars ι K F : Type} [Fintype I] [Fintype Vars] [Fintype ι]
    [Field K] [Field F] [Algebra K F] {B R : ℕ}
    (τ : F →+* ℂ) (x : Vars → ℤ) (A d Q : I → ℕ)
    (W : I → Fin 1 → ι × Fin 3 → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (q : I → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (u : I → F) (U : I → ℝ) (hu : ∀ t, 1 ≤ U t) (hub : ∀ t, ‖τ (u t)‖ ≤ U t)
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ (2:ℝ)^B)
    {L M : I → ℝ} (hL : ∀ t, 0 ≤ L t)
    (hW : ∀ t i j, simplexMass (MvPolynomial.map (τ.comp (algebraMap K F)) (W t i j)) ≤ L t)
    (hd : ∀ t i j, (W t i j).totalDegree ≤ d t)
    (hq : ∀ t, simplexMass (MvPolynomial.map (τ.comp (algebraMap K F)) (q t)) ≤ M t)
    (hQ : ∀ t, (q t).totalDegree ≤ Q t) :
    let D := fun t => Q t + A t*d t
    let mass := fun t => ((D t+1:ℕ) : ℝ)^Fintype.card (ι × Fin 3) *
      (((1 + (1:ℝ) * (Fintype.card (Vars ⊕ (ι × Fin 3)) * L t * ((Q t:ℝ) + d t)))^(A t) * M t) *
        ((2:ℝ)^B)^(D t)) * ((2:ℝ)^R)^(D t)
    let P := ∏ t, ∑ a ∈ discIndices 1 (A t), C (u t ^ a 0) *
      threeGridManySpecializeN6 F x (nodeDerivativePolynomial (zeroWordD (threeGridField (W t))) (q t) a)
    P.totalDegree ≤ ∑ t, D t ∧
    (∑ j ∈ P.support, ‖τ (P.coeff j)‖) * ((2:ℝ)^R)^(∑ t, D t) ≤
      ∏ t, ((A t : ℝ)+1) * ((U t)^(A t) * mass t) := by
  classical
  intro D mass P
  have h := threeGridTruncBudgetN6 (R := R) τ x A d Q W q (fun t a => u t ^ a 0) hx hL hW hd hq hQ
  refine ⟨h.1,h.2.trans ?_⟩
  have hM (t : I) := (simplexMass_nonneg _).trans (hq t)
  have hm (t : I) : 0 ≤ mass t := by
    have := hM t
    have := hL t
    unfold mass
    positivity
  refine Finset.prod_le_prod₀ (fun t _ => Finset.sum_nonneg fun a _ =>
    mul_nonneg (norm_nonneg _) (hm t)) ?_
  intro t _
  have ha (a : Fin 1 → ℕ) (ha : a ∈ discIndices 1 (A t)) : a 0 ≤ A t := by
    simpa using (mem_discIndices _ _ _).mp ha
  have hc : (discIndices 1 (A t)).card ≤ A t + 1 := by
    let f : ↥(discIndices 1 (A t)) → Fin (A t + 1) := fun a =>
      ⟨a.val 0,Nat.lt_succ_of_le (ha _ a.property)⟩
    have hf : Function.Injective f := by
      intro a b e
      apply Subtype.ext
      funext i
      fin_cases i
      exact congrArg Fin.val e
    simpa using Fintype.card_le_of_injective f hf
  have hu0 := zero_le_one.trans (hu t)
  calc
    _ ≤ ∑ _a ∈ discIndices 1 (A t), (U t)^(A t) * mass t := by
      refine Finset.sum_le_sum fun a hmem => mul_le_mul_of_nonneg_right ?_ (hm t)
      rw [map_pow,norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hub t) _).trans (pow_le_pow_right₀ (hu t) (ha a hmem))
    _ = ((discIndices 1 (A t)).card : ℝ) * ((U t)^(A t) * mass t) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (mul_nonneg (pow_nonneg hu0 _) (hm t))
#print axioms threeGridWeightBudgetN6
end Q484.ChartPhysical
