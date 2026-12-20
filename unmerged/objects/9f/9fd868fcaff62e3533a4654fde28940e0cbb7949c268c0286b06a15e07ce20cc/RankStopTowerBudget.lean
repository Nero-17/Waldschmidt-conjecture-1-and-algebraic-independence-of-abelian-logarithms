import Q484.HeightFull.RankStopTowerWindow
namespace Q484.CompareFull.Split
open Q484.Signed.Direct Q484.TraceNext Q484.Scales Q484.MovingCompare Q484.Upper Filter

theorem rankStopTowerBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α : ℝ} (ha : 0 ≤ α) (hα : α < exponent d k)
    (bMin aMin pMin uMin s₀ : ℕ) (AMin cutMin : ℝ) :
    let b := max bMin (k+59)
    let a := max aMin (b+8)
    let u₀ := max uMin (max 41 (a+4))
    let p₁ := max pMin 1
    let A₀ := max AMin 1
    let Ccut := max cutMin 1
    let α₁ := (α + exponent d k)/2
    bMin ≤ b ∧ k+59 ≤ b ∧ aMin ≤ a ∧ b+8 ≤ a ∧
    uMin ≤ u₀ ∧ 41 ≤ u₀ ∧ a+4 ≤ u₀ ∧ pMin ≤ p₁ ∧ 1 ≤ p₁ ∧
    AMin ≤ A₀ ∧ 0 ≤ A₀ ∧ cutMin ≤ Ccut ∧ 1 ≤ Ccut ∧
    α < α₁ ∧ 0 < α₁ ∧ α₁ < exponent d k ∧
    let C := 2*b+a+200
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := precision α₁ m Δ
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    let lim := P₀*R^(((C+130:ℕ):ℝ)-1)
    let cap := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let costU := (m:ℝ)*R^(b+a+200)*R^70
    let polyCost := P*R^(b+14)*R^(b+11)*R^70
    let M := (m:ℝ)*R^(b+a+271)
    2 ≤ R ∧ (s₀:ℝ) ≤ R^64 ∧ 0 ≤ M ∧
    costU ≤ cap*Real.log 2 ∧ costU ≤ cap ∧
    M ≤ (m:ℝ)*R^((b+a+271:ℕ):ℝ) ∧
    (m:ℝ)*R^25 ≤ M ∧ M ≤ lim ∧ P ≤ lim ∧
    costU + 2*polyCost ≤ lim ∧
    ⌈Ccut*P⌉₊ + jetOrder m ≤ ⌈Ccut*P₀⌉₊ + jetOrder m ∧
    polyCost ≤ lim := by
  intro b a u₀ p₁ A₀ Ccut α₁
  have h₁ : α < α₁ := by unfold α₁; linarith
  have h₂ : α₁ < exponent d k := by unfold α₁; linarith
  have h₃ := ha.trans_lt h₁
  exact ⟨le_max_left _ _,le_max_right _ _,le_max_left _ _,le_max_right _ _,
    le_max_left _ _,(le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _),le_max_left _ _,le_max_right _ _,
    le_max_left _ _,zero_le_one.trans (le_max_right _ _),le_max_left _ _,le_max_right _ _,
    h₁,h₃,h₂,rankStopTowerWindow scale h₃ h₂.le b a (le_max_right _ _) s₀ Ccut (le_max_right _ _)⟩
#print axioms rankStopTowerBudget
end Q484.CompareFull.Split
