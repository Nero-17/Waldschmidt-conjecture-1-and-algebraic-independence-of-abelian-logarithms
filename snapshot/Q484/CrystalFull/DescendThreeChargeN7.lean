import Q484.CrystalFull.DescendThreeTowerN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
theorem descendThreeChargeN7 {A S τ K : Type} [Field K] [NumberField K]
    (good : A → Prop) (z values : A → τ → K) (Q : S → MvPolynomial τ K)
    (den : Ideal (𝓞 K)) (r : InfinitePlace K → ℝ) (budget : ℝ)
    (heq : ∀ y, good y → values y = z y)
    (h : den ≠ ⊥ ∧ (∀ s y, IdealClears den (eval (z y) (Q s))) ∧
      (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) s y, ‖v.embedding (eval (z y) (Q s))‖ ≤ Real.exp (r v)) ∧
      normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r = budget) :
    den ≠ ⊥ ∧ (∀ s y, good y → IdealClears den (eval (values y) (Q s))) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) s y, good y → ‖v.embedding (eval (values y) (Q s))‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r = budget := by
  obtain ⟨hne,hclear,hpos,hbound,hcost⟩ := h
  refine ⟨hne,?_,hpos,?_,hcost⟩
  · intro s y hy
    rw [heq y hy]
    exact hclear s y
  · intro v s y hy
    rw [heq y hy]
    exact hbound v s y
#print axioms descendThreeChargeN7
end Q484.ChartPhysical
