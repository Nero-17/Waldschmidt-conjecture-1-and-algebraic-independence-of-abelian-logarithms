import Q484.CrystalFull.DescendThreeChargeN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
theorem descendThreeChargeMapN7 {A A' S τ K : Type} [Field K] [NumberField K]
    (good : A → Prop) (good' : A' → Prop) (f : A' → A)
    (values : A → τ → K) (Q : S → MvPolynomial τ K)
    (den : Ideal (𝓞 K)) (r : InfinitePlace K → ℝ) (budget : ℝ)
    (hf : ∀ y, good' y → good (f y))
    (h : den ≠ ⊥ ∧
    (∀ s y, good y → IdealClears den (eval (values y) (Q s))) ∧
    (∀ v, 0 ≤ r v) ∧
    (∀ (v : InfinitePlace K) s y, good y →
      ‖v.embedding (eval (values y) (Q s))‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r = budget) :
    den ≠ ⊥ ∧
    (∀ s y, good' y → IdealClears den (eval (values (f y)) (Q s))) ∧
    (∀ v, 0 ≤ r v) ∧
    (∀ (v : InfinitePlace K) s y, good' y →
      ‖v.embedding (eval (values (f y)) (Q s))‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r = budget := by
  obtain ⟨hne,hclear,hpos,hbound,hcost⟩ := h
  exact ⟨hne,fun s y hy => hclear s (f y) (hf y hy),hpos,
    fun v s y hy => hbound v s (f y) (hf y hy),hcost⟩
#print axioms descendThreeChargeMapN7
end Q484.ChartPhysical
