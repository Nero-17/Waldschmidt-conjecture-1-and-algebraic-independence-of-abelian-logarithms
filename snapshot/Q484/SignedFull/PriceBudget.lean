import Q484.Quant.DiscOverhead
import Q484.Spectral.PlanarInput

namespace Q484.HeightGrid
open Q484.Spectral Q484.Criterion Q484.Quant Real

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
theorem cm_price_budget {Γ : Type*} {U s t m q digits deg : ℕ} {K : Type}
    [Fintype K] [Nonempty K] (family : StationFamily s (U:ℝ) Γ)
    (ht : t = U^100) (hm : 0 < m) (hq : (m:ℝ) * (4 * (U:ℝ)^102) ≤ q)
    (hc : Fintype.card (PairedIndex digits deg K) ≤ 2^U) :
    let tol := (2:ℝ)^(-((U:ℝ)^350))
    let Dhalf := 4 * (U:ℝ)^102
    let γ := (sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    0 < q ∧ 0 < Dhalf ∧ 0 ≤ tol ∧
    ((3 / log 2) * tol + Dhalf⁻¹) * (U:ℝ)^102 ≤ 1 ∧
    tol < 1 ∧ (3 / log 2) * tol + Dhalf⁻¹ < 1 ∧
    1 + family.scale * (log 3 / log 2) + (U:ℝ)^2 < (t:ℝ) * γ / 2 ∧
    family.scale * (log (Fintype.card (PairedIndex digits deg K)) / log 2) ≤ (U:ℝ)^2 := by
  intro tol Dhalf γ
  have hu : 8 ≤ (U:ℝ) := le_trans (by norm_num : (8:ℝ) ≤ 40) family.hu
  have hu' : 8 ≤ U := by exact_mod_cast hu
  have up : 0 < U := by omega
  have hD : 0 < Dhalf := by unfold Dhalf; positivity
  have scale := family.bounds.2.trans (show (2:ℝ) ≤ U by linarith)
  obtain ⟨htol,hsmall,hbudget⟩ := Q484.Scales.upper_tolerance
    (D := Dhalf) (z := (U:ℝ)^102) hu' le_rfl le_rfl
  refine ⟨Nat.cast_pos.mp ((mul_pos (Nat.cast_pos.mpr hm) hD).trans_le hq),hD,
    by unfold tol; positivity,hbudget,htol,hsmall,?_,paired_overhead hc family.bounds.1.le scale⟩
  rw [ht,Nat.cast_pow]
  exact disc_path_budget hu scale

end Q484.HeightGrid
