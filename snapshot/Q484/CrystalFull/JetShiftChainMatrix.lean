import Q484.CrystalFull.JetShiftChain
import Q484.CrystalFull.JetShiftMatrix

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]

theorem jetShiftMatrix_chain (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ q*((d.degree:ℝ)+1)) :
    (jetShiftMatrix P a b).map PowerSeries.derivative =
      ∑ k : σ, PowerSeries.C (b k) • jetShiftMatrix (P.map (pderiv k)) a b := by
  ext i j : 1
  rw [Matrix.sum_apply]
  exact jetShiftSeries_chain (P i j) a b hr hr' ha hb (hP i j)

theorem jetShiftMatrix_cleared (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ q*((d.degree:ℝ)+1))
    (δ : PowerSeries K) (M : σ → Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (comp : ∀ k, δ • jetShiftMatrix (P.map (pderiv k)) a b = M k * jetShiftMatrix P a b) :
    δ • (jetShiftMatrix P a b).map PowerSeries.derivative =
      (∑ k : σ, PowerSeries.C (b k) • M k) * jetShiftMatrix P a b := by
  rw [jetShiftMatrix_chain P a b hr hr' ha hb hP,Finset.smul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [smul_comm,comp,smul_mul_assoc]

end Q484.CrystalFull
