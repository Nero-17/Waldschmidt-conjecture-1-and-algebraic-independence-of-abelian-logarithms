import Q484.CrystalFull.JetShiftEvalLayer
import Q484.CrystalFull.JetShiftMatrix
import Q484.CrystalFull.JetMovingEndpoint
import Q484.CrystalFull.JetShiftSwap
import Q484.CrystalFull.JetShiftAll
import Q484.CrystalFull.JetShiftDet

namespace Q484.CrystalFull
variable {σ K : Type*} [NormedField K] [Fintype σ] [IsUltrametricDist K] [CompleteSpace K]

theorem jetShiftSeries_endpoint_sum (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1))
    (u : K) (hu : ‖u‖ < 1) (conv : jetShiftSeries P a b ∈ jetConvergent u) :
    jetAt u ⟨jetShiftSeries P a b,conv⟩ = ∑' D, ∑' n, jetShiftLayer P a b D n * u^n := by
  let s := max r ‖u‖
  have rs : r ≤ s := le_max_left _ _
  have us : ‖u‖ ≤ s := le_max_right _ _
  have pos := hr.trans rs
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hP 0)
  let f := fun D n : ℕ => jetShiftLayer P a b D n * u^n
  have h (D n : ℕ) : ‖f D n‖ ≤ if n ≤ D then q*((D:ℝ)+1)*s^D else 0 := by
    have layer := jetShiftLayer_bound P a b pos (fun j => (ha j).trans rs) hb hP D n
    unfold f
    rw [norm_mul,norm_pow]
    split
    next h =>
      rw [if_pos h] at layer
      have hh := mul_le_mul layer (pow_le_pow_left₀ (norm_nonneg _) us n)
        (pow_nonneg (norm_nonneg _) n) (by positivity)
      rw [mul_assoc (q*((D:ℝ)+1)),← pow_add,Nat.sub_add_cancel h] at hh
      exact hh
    next h =>
      rw [if_neg h,mul_zero] at layer
      rw [norm_le_zero_iff.mp layer,norm_zero,zero_mul]
  rw [← jetShiftSwap f hq pos (max_lt hr' hu) h,jetAt_apply]
  apply tsum_congr
  intro n
  exact ((jetShiftSeries_all P a b hr hr' ha hb hP n).mul_right (u^n)).tsum_eq.symm

theorem jetShiftSeries_endpoint (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1))
    (u : K) (hu : ‖u‖ < 1) (conv : jetShiftSeries P a b ∈ jetConvergent u) :
    jetAt u ⟨jetShiftSeries P a b,conv⟩ = Q484.Crystal.traceTransportValue (a+u•b) P := by
  have h (i : σ) : ‖(a+u•b) i‖ ≤ max r ‖u‖ := by
    change ‖a i + u * b i‖ ≤ _
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_mul]
    exact max_le_max (ha i) (mul_le_of_le_one_right (norm_nonneg _) (hb i))
  rw [jetShiftSeries_endpoint_sum P a b hr hr' ha hb hP u hu conv,
    ← jetShiftLayer_total P a b u (hr.trans (le_max_left _ _)) (max_lt hr' hu) h hP]
  exact tsum_congr (jetShiftLayer_eval P a b u)

theorem jetShiftMatrix_endpoint (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (a b : σ → K) {q r : ℝ} (hq : 1 ≤ q) (hr : 0 ≤ r) (hr' : r < 1)
    (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ i j d, ‖MvPowerSeries.coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (u : K) (hu : ‖u‖ < 1) (conv : ∀ i j, jetShiftMatrix P a b i j ∈ jetConvergent u) :
    jetEndpointMatrix u (jetShiftMatrix P a b) conv =
      P.map (Q484.Crystal.traceTransportValue (a+u•b)) := by
  ext i j : 1
  refine jetShiftSeries_endpoint (P i j) a b (q:=q) hr hr' ha hb ?_ u hu (conv i j)
  intro d
  have hn := mul_nonneg (by linarith : 0 ≤ q) (Nat.cast_nonneg (α:=ℝ) d.degree)
  exact (hP i j d).trans (max_le (by linarith) (by linarith))

end Q484.CrystalFull
