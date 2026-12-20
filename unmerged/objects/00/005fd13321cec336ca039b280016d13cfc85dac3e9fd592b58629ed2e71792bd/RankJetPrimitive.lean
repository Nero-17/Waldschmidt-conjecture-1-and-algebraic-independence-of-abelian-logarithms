import Q484.HeightFull.ChosenPointShift
import Q484.HeightFull.TranslatedHValue
namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K] [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1500000
private def primitiveJet (b : ℕ → K) : ℕ → K
  | 0 => 0
  | n+1 => -b n

theorem rankJetPrimitive (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {x y b : ℕ → K} {g₂ z t q : K} (jet : HJet x y b g₂)
    (hb : ∀ n, ‖b n‖ ≤ ((p:ℝ)^3)^(n+1))
    (hz : ‖z‖ ≤ ((p:ℝ)^6)⁻¹) (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹) :
    hValue (hJetKernel (jetShift x z) (jetShiftB b z t 0)) q +
      hValue (hJetKernel x (b 0)) z =
      hValue (hJetKernel x (b 0)) (z+q) + -t*q := by
  have h (n : ℕ) : ‖primitiveJet b n‖ ≤ ((p:ℝ)^3)^(n+0) := by
    cases n with
    | zero => simp [primitiveJet]
    | succ n => simpa [primitiveJet] using hb n
  have eval (u : K) : hValue (hJetKernel x (b 0)) u = jetShift (primitiveJet b) u 0 := by
    unfold hValue jetShift
    apply tsum_congr
    intro n
    rw [hJetKernel,coeff_mk]
    match n with
    | 0 => simp [primitiveJet]
    | 1 => simp [primitiveJet]
    | n+2 => simp [primitiveJet,jet.db,neg_div]
  have deriv (n : ℕ) : jetShift (primitiveJet b) z (n+1) = -jetShift b z n := by
    unfold jetShift
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    rw [show n+1+j=n+j+1 by omega,primitiveJet,neg_div,neg_mul]
  have single (k : ℕ) (v : K) :
      HasSum (fun i : ℕ => if i = k then v else 0) v := by
    simpa using hasSum_single (f:=fun i : ℕ => if i = k then v else 0) k (by intro i hi; simp [hi])
  rw [eval,eval,← eq_sub_iff_add_eq]
  refine HasSum.tsum_eq ?_
  have hs := ((chosenPointShift p 0 h hz hq).add (single 1 (-t*q))).sub
    (single 0 (jetShift (primitiveJet b) z 0))
  apply hs.congr_fun
  intro n
  rw [hJetKernel,coeff_mk]
  match n with
  | 0 => simp
  | 1 => simp [deriv,jetShiftB]; ring
  | n+2 =>
    have e : jetShift b z (n+1) = jetShift x z n := by
      unfold jetShift
      apply tsum_congr
      intro j
      rw [show n+1+j=n+j+1 by omega,jet.db]
    simp [deriv,e,neg_div]
#print axioms rankJetPrimitive
end Q484.HeightDisk

