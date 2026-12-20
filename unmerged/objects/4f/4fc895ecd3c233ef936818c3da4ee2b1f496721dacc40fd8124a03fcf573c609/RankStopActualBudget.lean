import Q484.HeightFull.ChosenJointRates
namespace Q484.CompareFull.Split
open Q484.Scales Q484.MovingCompare Filter

theorem rankStopActualBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (hα : α₁ ≤ exponent d k) (b₀ a₀ : ℕ) :
    let C := 2*b₀+a₀+200
    let cM := ((b₀+a₀+271:ℕ):ℝ)
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    let costU := (m:ℝ)*R^(b₀+a₀+200)*R^70
    let polyCost := P*R^(b₀+14)*R^(b₀+11)*R^70
    let M := (m:ℝ)*R^(b₀+a₀+271)
    let small := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let W₀ := (m:ℝ)*R^((C+130:ℕ):ℝ)
    let lim := P*R^(((C+130:ℕ):ℝ)-1)
    costU ≤ small*Real.log 2 ∧ costU ≤ small ∧ 0 ≤ M ∧
    20*W₀ ≤ P*R^((C+131:ℕ):ℝ) ∧ M ≤ (m:ℝ)*R^cM ∧
    (m:ℝ)*R^25 ≤ M ∧ M ≤ lim ∧ Q484.Scales.precision α₁ m Δ ≤ lim ∧
    costU + 2*polyCost ≤ lim := by
  intro C cM
  exact chosenJointRates scale hα b₀ a₀ C (by unfold C; omega) (by unfold C; omega) (cM:=cM) le_rfl
#print axioms rankStopActualBudget
theorem rankStopActualBudgetWide {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (hα : α₁ ≤ exponent d k) (b₀ a₀ : ℕ) {cA : ℝ} (hcA : ((2*b₀+a₀+200+131:ℕ):ℝ) ≤ cA) :
    let C := 2*b₀+a₀+200
    let cM := ((b₀+a₀+271:ℕ):ℝ)
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    let costU := (m:ℝ)*R^(b₀+a₀+200)*R^70
    let polyCost := P*R^(b₀+14)*R^(b₀+11)*R^70
    let M := (m:ℝ)*R^(b₀+a₀+271)
    let small := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let W₀ := (m:ℝ)*R^((C+130:ℕ):ℝ)
    let lim := P*R^(((C+130:ℕ):ℝ)-1)
    costU ≤ small*Real.log 2 ∧ costU ≤ small ∧ 0 ≤ M ∧
    20*W₀ ≤ P*R^cA ∧ M ≤ (m:ℝ)*R^cM ∧
    (m:ℝ)*R^25 ≤ M ∧ M ≤ lim ∧ Q484.Scales.precision α₁ m Δ ≤ lim ∧
    costU + 2*polyCost ≤ lim := by
  intro C cM
  filter_upwards [rankStopActualBudget scale hα b₀ a₀,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i h hr
  obtain ⟨h₁,h₂,h₃,h₄,rest⟩ := h
  refine ⟨h₁,h₂,h₃,h₄.trans ?_,rest⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hcA) (by positivity)
#print axioms rankStopActualBudgetWide
end Q484.CompareFull.Split

