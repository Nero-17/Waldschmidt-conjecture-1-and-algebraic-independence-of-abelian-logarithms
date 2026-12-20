import Q484.QuantFull.SourceTorus
import Q484.MixedFull.MarkedDirectionBound
namespace Q484.ChartPhysical
open Q484.Mixed Q484.QuantTheta Q484.Readout Q484.Main
variable {n d : ℕ} {T : Type} [Fintype T] [DecidableEq T]

theorem mixedSourceNorm (e : Fin d ≃ Letter (Fin n ⊕ T)) (a : T → ℤ)
    (z : Fin n ⊕ T → ℂ) {A B : ℝ}
    (ha : (∑ i, |(a i : ℝ)|) ≤ A) (hB : 0 ≤ B) (hz : ∀ i, ‖z (.inr i)‖ ≤ B) :
    ‖sourceTorusLinear e a z‖ ≤ A * (2 * Real.pi + B) := by
  unfold sourceTorusLinear
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, mul_comm _ ‖markLinear e‖]
  exact markedDirection_budget e a (fun i => z (.inr i)) ha hB hz

theorem mixedSourceNormScale (e : Fin d ≃ Letter (Fin n ⊕ T)) (a : T → ℤ)
    (z : Fin n ⊕ T → ℂ) {P R B : ℝ} (d₀ : ℕ)
    (hP : 0 ≤ P) (hB : 0 ≤ B) (hR : 2 * Real.pi + B ≤ R)
    (ha : (∑ i, |(a i : ℝ)|) ≤ P * R ^ d₀) (hz : ∀ i, ‖z (.inr i)‖ ≤ B) :
    ‖sourceTorusLinear e a z‖ ≤ P * R ^ (d₀ + 1) := by
  have hr : 0 ≤ R := le_trans (by positivity : 0 ≤ 2 * Real.pi + B) hR
  rw [pow_succ, ← mul_assoc]
  exact (mixedSourceNorm e a z ha hB hz).trans (mul_le_mul_of_nonneg_left hR (by positivity))

#print axioms mixedSourceNormScale
end Q484.ChartPhysical
