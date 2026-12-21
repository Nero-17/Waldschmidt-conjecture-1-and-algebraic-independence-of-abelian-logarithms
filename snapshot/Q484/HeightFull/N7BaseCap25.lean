import Q484.HeightFull.N7BaseArch24
import Q484.HeightFull.N7SourceBudget24

namespace Q484.HeightFull
open Q484.Mixed Q484.Readout Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread NumberField Q484.HeightGrid Q484.Height
open Q484.Main Q484.Signed Q484.Signed.Direct Q484.HeightGrid.Direct Q484.Criterion
open Q484.Upper Q484.FourierCut Q484.HeightComplex
open scoped Classical

theorem n7BaseCap25 {F ρ : Type} [Field F] [NumberField F] [Fintype ρ]
    (dim l A J d b n c : ℕ) (H G B U V aMax reserve arch : ℝ)
    (baseJet₀ aa : InfinitePlace F → ℝ)
    (charge : ∀ v, Real.log (max 1
      ((Fintype.card (JetIndex dim (J+1)) : ℝ) *
        (mixedGridArchBound ρ dim l A J d b H G B *
          (Real.exp (U * baseJet₀ v) * (max 1 V)^J)))) ≤ aa v * Real.log 2)
    (ceiling : ∀ v, aa v ≤ aMax)
    (ha : 0 ≤ aMax)
    (hr : 1 + c * (((n : ℝ)+1)^c * (((n : ℝ)+1)^c + 1)) ≤ (2 : ℝ) ^ reserve)
    (harch : aMax + reserve ≤ arch) :
    ∃ r : InfinitePlace F → ℝ,
      (∀ v, mixedGridArchBound ρ dim l A J d b H G B ≤ r v) ∧
      (∀ v, (Fintype.card (JetIndex dim (J+1)) : ℝ) *
        (r v * (Real.exp (U * baseJet₀ v) * (max 1 V)^J)) ≤ (2:ℝ)^aa v) ∧
      (∀ v, 0 ≤ aa v) ∧ (∀ v, aa v ≤ aMax) ∧
      (2:ℝ)^aMax + c * (((n:ℝ)+1)^c * ((2:ℝ)^aMax * ((n:ℝ)+1)^c + 1)) ≤
        (2:ℝ)^arch := by
  refine ⟨fun _ => mixedGridArchBound ρ dim l A J d b H G B, fun _ => le_rfl,
    ?_, ?_, ceiling, n7SourceBudget24 n c ha hr harch⟩
  · intro v
    have h := Real.exp_le_exp.mpr (charge v)
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)),
      mul_comm (aa v), ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at h
    exact le_trans (le_max_right _ _) h
  · intro v
    have h := (Real.log_nonneg (le_max_left _ _)).trans (charge v)
    exact nonneg_of_mul_nonneg_left h (Real.log_pos (by norm_num : (1:ℝ) < 2))

#print axioms n7BaseCap25
end Q484.HeightFull
