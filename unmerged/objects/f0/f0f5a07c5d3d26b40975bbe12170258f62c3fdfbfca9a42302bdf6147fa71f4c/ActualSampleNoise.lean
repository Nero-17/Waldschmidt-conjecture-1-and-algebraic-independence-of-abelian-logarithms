import Q484.TraceNext.RealLoss
namespace Q484.TraceNext
open Q484.Scales Filter Asymptotics
set_option maxHeartbeats 2000000

theorem actualSampleNoise {M : ℕ → ℕ} {D : ℕ → ℝ}
    (hm : Tendsto M atTop atTop) (hd : Tendsto D atTop atTop)
    (hr : (fun i => Real.log (smoothR (M i))) =o[atTop] (fun i => Real.log (D i)))
    (hl : (fun i => Real.log (D i)) =o[atTop] (fun i => Real.log (M i : ℝ)))
    {a z E : ℝ} (ha : 0 < a) (hz : 41 ≤ z) (hE : 6*z+1 ≤ E) (t : ℝ) :
    ∀ᶠ i in atTop,
    let m := (M i : ℝ)
    let R := smoothR (M i)
    let P := m*D i^(2*a)
    let W := P*R^(max (E+3) t)
    let L := W*R^2
    let x := (2:ℝ)^(-(P*R^(max (E+3) t + 2 + 1)))
    let y := (2:ℝ)^(-2*m^3)
    let noise := (2:ℝ)^(P*R^E)*(x+y)+x
    10 ≤ m ∧ 10 ≤ R ∧ 1 ≤ W ∧ L ≤ m^2 ∧ P*R^t ≤ L ∧
    0 ≤ noise ∧ noise ≤ (2:ℝ)^(-4*L) ∧
    max 1 ((2:ℝ)^(P*(2*R)^(2*(z+1)+1))) + noise ≤ (2:ℝ)^W ∧
    (2:ℝ)^(P*R^(3*(2*z)+1)) ≤ (2:ℝ)^W := by
  filter_upwards [realLossSquare hm hd hr hl ha (max (E+3) t+2),
    (tendsto_natCast_atTop_atTop.comp hm).eventually (eventually_ge_atTop (10:ℝ)),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 10),
    hd.eventually (eventually_ge_atTop 1)] with i hs hm₀ hr₀ hd₀
  intro m R P W L x y noise
  have hm' : 10 ≤ m := hm₀
  have hR : 10 ≤ R := hr₀
  have hR1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := by linarith
  have hP : 10 ≤ P := hm'.trans (le_mul_of_one_le_right (by linarith)
    (Real.one_le_rpow hd₀ (by positivity)))
  have hp : 0 < P := by linarith
  have hu := le_max_left (E+3) t
  have hW : 10 ≤ W := hP.trans (le_mul_of_one_le_right hp.le
    (Real.one_le_rpow hR1 (by linarith)))
  have hw : 1 ≤ W := by linarith
  have hL : W ≤ L := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hR1)
  have hL' : 1 ≤ L := hw.trans hL
  have hpow : P*R^(max (E+3) t+2) = L := by
    rw [Real.rpow_add hr0, Real.rpow_two, ← mul_assoc]; rfl
  have hs' : L ≤ m^2 := hpow.ge.trans hs
  have ht : P*R^t ≤ L := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR1 (le_max_right _ _)) hp.le).trans hL
  have hE' : P*R^E ≤ W := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) hp.le
  have h₂ : (0:ℝ) < 2 := by norm_num
  have h₂' : (1:ℝ) ≤ 2 := by norm_num
  have hx : x ≤ (2:ℝ)^(-10*L) := by
    apply Real.rpow_le_rpow_of_exponent_le h₂'
    rw [Real.rpow_add hr0 (max (E+3) t+2) 1, Real.rpow_one, ← mul_assoc P, hpow]
    linarith [mul_le_mul_of_nonneg_left hR (zero_le_one.trans hL')]
  have hy : y ≤ (2:ℝ)^(-10*L) := by
    apply Real.rpow_le_rpow_of_exponent_le h₂'
    rw [pow_succ m 2]
    linarith [mul_le_mul_of_nonneg_left hm' (sq_nonneg m), sq_nonneg m]
  have hxy : x+y ≤ (2:ℝ)^(-10*L+1) := by
    rw [Real.rpow_add_one h₂.ne',mul_two]
    exact add_le_add hx hy
  have hn : noise ≤ (2:ℝ)^(-4*L) := by
    have hfirst := mul_le_mul_of_nonneg_left hxy (by positivity : 0 ≤ (2:ℝ)^(P*R^E))
    rw [← Real.rpow_add h₂] at hfirst
    have hf := hfirst.trans (Real.rpow_le_rpow_of_exponent_le h₂' (by linarith :
      P*R^E+(-10*L+1) ≤ -4*L-1))
    have hx' := hx.trans (Real.rpow_le_rpow_of_exponent_le h₂' (by linarith :
      -10*L ≤ -4*L-1))
    refine (add_le_add hf hx').trans ?_
    rw [← mul_two, ← Real.rpow_add_one h₂.ne', sub_add_cancel]
  refine ⟨hm',hR,hw,hs',ht,by unfold noise x y; positivity,hn,?_,?_⟩
  · have h₀ : P*(2*R)^(2*(z+1)+1) ≤ P*R^E := by
      apply mul_le_mul_of_nonneg_left _ hp.le
      refine (Real.rpow_le_rpow (by positivity) (by nlinarith : 2*R ≤ R^(2:ℕ))
        (by linarith : 0 ≤ 2*(z+1)+1)).trans ?_
      rw [← Real.rpow_two, ← Real.rpow_mul hr0.le]
      exact Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
    have hgap : P*R^E+1 ≤ W := by
      have hpe : 1 ≤ P*R^E := one_le_mul_of_one_le_of_one_le (by linarith)
        (Real.one_le_rpow hR1 (by linarith))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith : E+1 ≤ max (E+3) t)) hp.le)
      rw [Real.rpow_add hr0,Real.rpow_one,← mul_assoc]
      linarith [mul_le_mul_of_nonneg_left hR (zero_le_one.trans hpe)]
    have htop := Real.one_le_rpow h₂' (by linarith : 0 ≤ W-1)
    refine (add_le_add (max_le htop (Real.rpow_le_rpow_of_exponent_le h₂' (by linarith)))
      (hn.trans (Real.rpow_le_rpow_of_exponent_le h₂' (by linarith : -4*L ≤ W-1)))).trans ?_
    rw [← mul_two, ← Real.rpow_add_one h₂.ne', sub_add_cancel]
  · exact Real.rpow_le_rpow_of_exponent_le h₂' (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)) hp.le)

end Q484.TraceNext
