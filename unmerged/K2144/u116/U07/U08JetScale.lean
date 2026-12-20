import Q484.Main.JetCorrBudget
namespace Q484.Main
open Q484.PositiveSection Q484.Smooth Q484.Scales Q484.Corners Q484.Compression
open NumberField Filter
set_option maxHeartbeats 800000 in

/-- The identity slot records the correction itself. A single ideal,
raised to the number of registers, clears every repeated diagonal block. -/
theorem jet_corr_paper_scale {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) {a : ℝ} (ha : 0 < a) (E b : ℝ) :
    ∀ᶠ i in atTop, ∀ {Base K : Type} [Field Base] [NumberField Base]
    [Field K] [NumberField K] [Algebra Base K]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (Λ T : Type) [DecidableEq Λ] [DecidableEq T]
    {G Ξ : Type} [Fintype G] [DecidableEq G] {d J : ℕ}
    [DecidableEq (JetIndex d J)]
    (Z : Ξ → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (rate : letterRates p place ((m i:ℝ) * smoothR (m i)^E) (fun i : Option Ξ => Option.elim i 1 Z * U))
    ,
    let corr := globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : Fin k × Fin ⌈X (m i)^3⌉₊ => U))
    ∃ den : Ideal (𝓞 K), den ≠ ⊥ ∧ normalizedLogNorm den ≤ precision a (m i) (D i) * smoothR (m i)^b ∧
      (∀ i j, IdealClears den (corr i j)) ∧
      ∀ (τ : K →+* ℂ) row col, ‖τ (corr row col)‖ ≤ Real.exp (precision a (m i) (D i) * smoothR (m i)^b) := by
  filter_upwards [jet_corr_scale h k ha E b] with i hi
  intro Base K _ _ _ _ _ p _ place _ _ Λ T _ _ G Ξ _ _ d J _ Z U rate
  exact jet_corr_budget p place Λ T (Fin k × Fin ⌈X (m i)^3⌉₊) Z U rate hi

end Q484.Main
#print axioms Q484.Main.jet_corr_paper_scale
