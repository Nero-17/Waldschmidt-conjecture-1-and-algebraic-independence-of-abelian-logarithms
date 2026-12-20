import Q484.SignedFull.DirectGridTensorActual

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor MvPolynomial
open Q484.Scales Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 2000000

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem gridNetworkBudget (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (eD : ℕ)
    {m D : ℕ → ℕ} (scale : PaperScale m D) {k : ℕ} (hk : 0 < k)
    {e n : ℝ} (he : 0 < e) (hn : 0 ≤ n) (loss : ℝ) :
    ∀ᶠ i in atTop,
      let t := (auxU k (m i))^100
      let P₀ := (m i:ℝ)*(D i:ℝ)^e
      let ρ := smoothR (m i)
      let gain := P₀ * ρ^n
      let precision := P₀ * ρ^(n+6)
      let bound := (2:ℝ)^(P₀*ρ^loss)
      0 ≤ bound ∧
      2 * (gain * ρ^(5:ℝ)) + 1 ≤ precision ∧
      (2:ℝ)^(-precision) ≤ (2:ℝ)^(-2 * (gain * ρ^(5:ℝ))) / 2 ∧
      (∀ height bits : ℝ, height ≤ precision → bits ≤ P₀ * ρ^(n+5) →
        gridRawPrecision height bits t ≤ precision) ∧
      ∀ d : ℕ, d ≤ (m i)^eD → ∀ radius : ℝ, radius ≤ 1 →
        ∀ j : MarkParam I J → Fin (t*d+1),
          ‖gridTensor row col r U f a (some j)‖ + radius ≤ bound ∧
          ∀ y : MarkPower I J r, ‖gridTensor row col r U f a (some j) - y‖ ≤ radius → ‖y‖ ≤ bound := by
  filter_upwards [gridTensorActual row col r U f a eD scale k he loss,
    networkActualBudget scale hk he.le hn loss] with i grid fee
  intro t P₀ ρ gain precision bound
  have shared := fee precision (P₀*ρ^(n+5)) le_rfl le_rfl
  refine ⟨grid.1,shared.1,shared.2.2.2.2,fun h b hh hb => (fee h b hh hb).2.1,?_⟩
  intro d hd radius hr j
  have h := grid.2 d hd radius hr j
  refine ⟨h,fun y hy => ?_⟩
  have h' := norm_sub_le (gridTensor row col r U f a (some j)) (gridTensor row col r U f a (some j) - y)
  rw [sub_sub_cancel] at h'
  exact h'.trans ((add_le_add le_rfl hy).trans h)

#print axioms gridNetworkBudget
end Q484.Signed.Direct
