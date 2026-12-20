import Q484.CrystalFull.JetShiftGaugeEndpoint
import Q484.CrystalFull.JetShiftDet

namespace Q484.CrystalFull
open PowerSeries Matrix
variable {K σ : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]

theorem jetShiftGauge_inverse (u : K) {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (h : ∀ i j, L i j ∈ jetConvergent u)
    {α β k : PowerSeries K} (hl : L.map derivative = !![α,β;-k,-α] * L)
    (init : L.map constantCoeff = 1)
    {q : ℝ} (bound : ∀ i j (n : ℕ), ‖coeff n (L i j)‖ ≤ q*((n:ℝ)+1))
    (i j : Fin 2) : ‖(jetEndpointMatrix u L h)⁻¹ i j‖ ≤ q/(1-r)^2 := by
  have ha : (jetEndpointMatrix u L h)⁻¹ = (jetEndpointMatrix u L h).adjugate := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_adjugate,jetShiftDet u L h hl init,one_smul]
  rw [ha,Matrix.adjugate_fin_two]
  have b := jetShiftGauge_endpoint L bound u hu hr h
  fin_cases i <;> fin_cases j
  · exact b 1 1
  · simpa using (show ‖-(jetEndpointMatrix u L h 0 1)‖ ≤ q/(1-r)^2 by rw [norm_neg]; exact b 0 1)
  · simpa using (show ‖-(jetEndpointMatrix u L h 1 0)‖ ≤ q/(1-r)^2 by rw [norm_neg]; exact b 1 0)
  · exact b 0 0

theorem jetShiftGauge_frame (u : K) {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    {α β k : PowerSeries K} (hl : L.map derivative = !![α,β;-k,-α] * L)
    (init : L.map constantCoeff = 1)
    {q : ℝ} (bound : ∀ i j (n : ℕ), ‖coeff n (L i j)‖ ≤ q*((n:ℝ)+1))
    (c : jetConvergent u) (ξ : σ → Fin 2 → K)
    {N : ℝ} (hξ : ∀ t j, ‖ξ t j‖ ≤ N) (t : σ) (i : Fin 2) :
    let a := jetShiftFrame u (hu.trans_lt hr) L hl init bound c ξ
    ‖(a.B *ᵥ a.ξ t) i‖ ≤ q/(1-r)^2*N := by
  intro a
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (bound i i 0)
  have hn := (norm_nonneg _).trans (hξ t i)
  have b (j : Fin 2) : ‖a.B i j‖ ≤ q/(1-r)^2 :=
    jetShiftGauge_inverse u hu hr L a.conv hl init bound i j
  rw [Matrix.mulVec,dotProduct]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro j _
  rw [norm_mul]
  exact mul_le_mul (b j) (hξ t j) (norm_nonneg _) (by positivity)

end Q484.CrystalFull
