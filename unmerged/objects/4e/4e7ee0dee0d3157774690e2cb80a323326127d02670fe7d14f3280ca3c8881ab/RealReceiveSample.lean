import Q484.Scales.Paper
import Q484.MovingCompare.Spaces

import Q484.CompareFull.ReceiveJoint
namespace Q484.Mixed
open Q484.Scales Q484.MovingCompare Filter
set_option maxHeartbeats 2000000

private theorem realReceiveSize (B vcount degree : ℕ) {m R A : ℝ}
    (hm : 0 ≤ m) (hm' : m ≤ 2^R) (hr : 1 ≤ R)
    (hc : (vcount:ℝ)+1+B*(vcount:ℝ) ≤ R) (hd : (degree:ℝ) ≤ A) :
    ((degree:ℝ)+1)^vcount * ((2:ℝ)^A * ((m^B)^degree)^vcount) ≤
      (2:ℝ)^(A*R^2) := by
  have hA := (Nat.cast_nonneg (α := ℝ) degree).trans hd
  have hR := zero_le_one.trans hr
  have h2 : (0:ℝ) < 2 := by norm_num
  have hdeg : (degree:ℝ)+1 ≤ (2:ℝ)^(degree:ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show degree+1 ≤ 2^degree from Nat.lt_two_pow_self)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hdeg vcount)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hm hm' B) degree) vcount)
      (by positivity)) (by positivity) (by positivity)).trans ?_
  simp only [← Real.rpow_mul_natCast h2.le, ← Real.rpow_add h2]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    _ ≤ A*vcount + (A + R*B*A*vcount) := by gcongr
    _ ≤ (A*R)*((vcount:ℝ)+1+B*(vcount:ℝ)) := by
      have ha : A ≤ A*R := le_mul_of_one_le_right hA hr
      linarith only [ha,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) vcount)]
    _ ≤ (A*R)*R := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem realReceiveScale {seq : ℕ → ℕ} (htop : Tendsto seq atTop atTop)
    (B vcount : ℕ) {b₀ z : ℝ} (hz : b₀+5 ≤ z) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    ∀ P : ℝ, 0 ≤ P → ∀ degree : ℕ, (degree:ℝ) ≤ P*R^b₀ →
      ((degree:ℝ)+1)^vcount * ((2:ℝ)^(P*R^b₀) * (((m:ℝ)^B)^degree)^vcount) ≤
        (2:ℝ)^(P*R^(z-1)) := by
  have hu₀ := exp_little (F := fun i => (auxU 1 (seq i):ℝ)) (G := fun i => smoothR (seq i))
    ((htop.eventually (U_pos 1)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (smooth_top.comp htop) ((U_log 1).comp_tendsto htop) 1 (show (0:ℝ) < 1 by norm_num)
  filter_upwards [htop.eventually (eventually_ge_atTop 2),
    (smooth_top.comp htop).eventually
      (eventually_ge_atTop ((vcount:ℝ)+1+B*(vcount:ℝ))),
    hu₀.def zero_lt_one] with i hm hc hu
  intro m R P hP degree hd
  have hm2 : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hr : 1 ≤ R := le_trans (by
    linarith [Nat.cast_nonneg (α := ℝ) vcount, show (0:ℝ) ≤ B*(vcount:ℝ) by positivity] :
      (1:ℝ) ≤ (vcount:ℝ)+1+B*(vcount:ℝ)) hc
  have hR : 0 < R := zero_lt_one.trans_le hr

  have hx : 1 ≤ X m := by
    unfold X Real.logb
    rw [le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hm2
  have hU : (auxU 1 m:ℝ) ≤ R := by
    change ‖(auxU 1 m:ℝ)^(1:ℝ)‖ ≤ 1 * ‖R^(1:ℝ)‖ at hu
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_pos hR] using hu
  have hm' : (m:ℝ) ≤ 2^R := by
    have hX : X m ≤ R :=
      (show X m ≤ X m^(10*1:ℕ) by
        simpa only [pow_one] using pow_le_pow_right₀ hx (by decide : 1 ≤ 10*1)).trans
        ((Nat.le_ceil _).trans hU)
    exact (Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num)
      (by linarith : (0:ℝ) < m)).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hX)
  refine (realReceiveSize B vcount degree (Nat.cast_nonneg m) hm' hr hc hd).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  rw [mul_assoc, ← Real.rpow_natCast R 2, ← Real.rpow_add hR]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by
    norm_num; linarith)) hP

open Q484.Local Q484.Smooth Q484.Tensor MvPolynomial
open scoped NumberField

theorem realReceiveSample {K I R W P V : Type} [Field K] [NumberField K]
    [Fintype V] [DecidableEq V] {m gridPower sz : ℕ}
    (places : Finset P) (poly : P → R → W → Matrix I I (MvPolynomial V K))
    (degree : ℕ) (scale b₀ z : ℝ) (hm : 1 ≤ m) (hr : 1 ≤ smoothR m)
    (hscale : 0 ≤ scale) (hz : b₀+5 ≤ z)
    (size : ((degree:ℝ)+1)^Fintype.card V * ((2:ℝ)^(scale*(smoothR m)^b₀) *
      (((m:ℝ)^gridPower)^degree)^Fintype.card V) ≤ (2:ℝ)^(scale*(smoothR m)^(z-1)))
    (hpoly : ∀ v ∈ places, ∃ J : Ideal (𝓞 K), J ≠ ⊥ ∧
      normalizedLogNorm J ≤ scale*(smoothR m)^b₀*Real.log 2 ∧
      ∀ r w i j d, IdealClears J ((poly v r w i j).coeff d))
    (hd : ∀ v ∈ places, ∀ r w i j, (poly v r w i j).totalDegree ≤ degree)
    (arch : ∀ v ∈ places, ∀ (τ : K →+* ℂ) r w i j d,
      ‖τ ((poly v r w i j).coeff d)‖ ≤ (2:ℝ)^(scale*(smoothR m)^b₀))
    (grid : P → V → Fin sz → ℤ)
    (hgrid : ∀ v ∈ places, ∀ a j, (grid v a j).natAbs ≤ m^gridPower) :
    let left₁ := fun v (i : V → Fin sz) r w =>
      (poly v r w).map (eval (fun a => (grid v a (i a) : K)))
    ∀ v ∈ places, ∀ i, ∃ D : Ideal (𝓞 K), D ≠ ⊥ ∧
      normalizedLogNorm D ≤ scale*(smoothR m)^(z-1)*Real.log 2 ∧
      (∀ r w x y, IdealClears D (left₁ v i r w x y)) ∧
      ∀ r w (τ : K →+* ℂ) x y, ‖τ (left₁ v i r w x y)‖ ≤
        (2:ℝ)^(scale*(smoothR m)^(z-1)) := by
  intro left₁ v hv i
  obtain ⟨D,hD,hcost,clear⟩ := hpoly v hv
  refine ⟨D,hD,hcost.trans ?_,?_,?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) hscale) (Real.log_nonneg (by norm_num))
  · intro r w x y
    exact waveIntegerNodeDen D (poly v r w x y) (fun a => grid v a (i a)) (clear r w x y)
  · intro r w τ x y
    have hb : 1 ≤ (m:ℝ)^gridPower := one_le_pow₀ (by exact_mod_cast hm)
    have hx (a : V) : |(grid v a (i a) : ℝ)| ≤ (m:ℝ)^gridPower := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast hgrid v hv a (i a)
    have hM : 0 ≤ (2:ℝ)^(scale*(smoothR m)^b₀) := by positivity
    exact (sample_joint_arch τ (poly v r w x y) (fun a => grid v a (i a)) hM hb hx
      (fun d _ => arch v hv τ r w x y d) (hd v hv r w x y)).trans size

#print axioms realReceiveScale
#print axioms realReceiveSample
end Q484.Mixed
