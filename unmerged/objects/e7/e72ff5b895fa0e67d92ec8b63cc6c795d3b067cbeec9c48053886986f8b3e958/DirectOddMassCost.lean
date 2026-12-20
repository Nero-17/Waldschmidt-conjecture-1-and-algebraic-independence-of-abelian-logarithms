import Q484.SignedFull.DirectChartMassCost
import Q484.SignedFull.DirectOddArchCost
import Q484.SignedFull.DirectOddLiftCost
namespace Q484.Signed.Direct
open Q484.Local Q484.HeightGrid
set_option maxHeartbeats 2600000

noncomputable def oddArchM (F Y : Type) [Field F] [NumberField F] [Fintype Y]
    (vars D scale q : ℕ) (ρ a M P : ℝ) : ℝ :=
  let bound := 4*M + 80*P + 8*Real.logb 2 q + Real.logb 2 (Fintype.card Y) +
      2 * (ballThreshold F / Real.log 2)
  max (2*(D:ℝ)) (Real.logb 2 (Fintype.card Y) + ((D:ℝ)*vars +
    (max (a + ρ^192) bound + 1) + Real.logb 2 (max 1 (3*(scale:ℝ)))*D))

theorem directOddMassCost (F Y : Type) [Field F] [NumberField F] [Fintype Y]
    (vars D scale q : ℕ) {N c : ℕ} {ρ a M P : ℝ}
    (hr : 2 ≤ ρ) (hn : (N:ℝ) ≤ ρ^64) (hc : (c:ℝ) ≤ ρ^64) (ha : 0 ≤ a)
    (hq : 1 < q) (hM : 0 ≤ M) (hP : 0 ≤ P) :
    let e := ⌈M/(Real.log q / Real.log 2)⌉₊
    let m := 2*e + ⌈40*P/(Real.log q / Real.log 2)⌉₊+1
    let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (q:ℝ)^m / (q:ℝ)^e)^2
    let archT := (2:ℝ)^a + c * (((N:ℝ)+1)^c * ((2:ℝ)^a * ((N:ℝ)+1)^c + 1))
    let archM := oddArchM F Y vars D scale q ρ a M P
    ((D*2:ℕ):ℝ) ≤ archM ∧
      (Fintype.card Y:ℝ) * (((D:ℝ)+1)^vars * (archT + archLift) *
        (max 1 (3*(scale:ℝ)))^D) ≤ (2:ℝ)^archM := by
  intro e m archLift archT archM
  let bound := 4*M + 80*P + 8*Real.logb 2 q + Real.logb 2 (Fintype.card Y) +
      2 * (ballThreshold F / Real.log 2)
  have ht : archT ≤ (2:ℝ)^(a+ρ^192) := chosen_odd_arch_cost hr hn hc ha
  have hl : archLift ≤ (2:ℝ)^bound := (oddLiftCost F Y q M P hq hM hP).2.2
  constructor
  · push_cast
    rw [mul_comm]
    exact le_max_left _ _
  · have h := (directChartMassCost (Fintype.card Y) vars D scale ((2:ℝ)^(a+ρ^192)) ((2:ℝ)^bound)).2
    refine le_trans ?_ (le_trans h (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add ht hl) (by positivity)) (by positivity)) (by positivity)
    · unfold chartArchCost
      rw [Real.logb_rpow (by norm_num : (0:ℝ) < 2) (by norm_num),
          Real.logb_rpow (by norm_num : (0:ℝ) < 2) (by norm_num)]
      exact max_le ((show (D:ℝ) ≤ 2*D by linarith).trans (le_max_left _ _)) (le_max_right _ _)

#print axioms directOddMassCost
end Q484.Signed.Direct
