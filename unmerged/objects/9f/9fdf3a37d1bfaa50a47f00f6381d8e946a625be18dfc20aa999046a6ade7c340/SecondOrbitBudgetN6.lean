import Q484.ExtensionsFull.OrbitPrice
namespace Q484.Unnumbered20
open Filter Q484.Scales Q484.Smooth NumberField
set_option maxHeartbeats 3000000

/-- The same estimate for the original slice (d=0) and every integral grid.
P is the base scale, either the sequence index or the higher precision. -/
theorem secondOrbitBudgetN6 {F : Type} [Field F] [NumberField F]
    (R T : Ideal (𝓞 F)) (waves dim len d n : ℕ)
    (P radius E W C D M gridBound : ℝ)
    (hP : 2 ≤ P) (hr : 16 ≤ radius) (he : 0 ≤ E)
    (hl : 4 * (len:ℝ) ≤ radius) (hn : (n:ℝ) ≤ radius)
    (hw : 0 ≤ W) (hc : 0 ≤ C) (hd : 0 ≤ D) (hm : 0 ≤ M) :
    let K := P * radius^E
    let Q := (2:ℝ)^K
    normalizedLogNorm R / Real.log 2 ≤ K → normalizedLogNorm T / Real.log 2 ≤ K →
    (waves:ℝ) ≤ Q → (dim:ℝ) ≤ Q → W ≤ Q → C ≤ Q → D ≤ Q → M ≤ Q →
    (d:ℝ) * Real.logb 2 (max 1 gridBound) ≤ K →
    (2 * normalizedLogNorm R + (n:ℝ) * (2 * normalizedLogNorm R +
      normalizedLogNorm (T^len))) / Real.log 2 +
    Real.logb 2 (max 1 ((dim:ℝ)^(n+1) * D^2 *
      ((waves:ℝ) * (W * ((1 + (dim:ℝ)*M)^len * (max 1 gridBound)^(len*d))) + C)^n))
      ≤ P * radius^(E+3) := by
  intro K Q hR hT hwaves hdim hW hC hD hM hg
  have hr1 : 1 ≤ radius := by linarith
  have hr0 : 0 < radius := by linarith
  have hk : 2 ≤ K := hP.trans
    (le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hr1 he))
  have hk0 : 0 ≤ K := by linarith
  have hQ : 2 ≤ Q := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ K by linarith)
  have hq : 0 ≤ Q := by linarith
  have h₁ : 1+(dim:ℝ)*M ≤ Q^3 := by
    have h := mul_le_mul hdim hM hm hq
    nlinarith only [h,hQ,mul_le_mul_of_nonneg_right hQ (sq_nonneg Q)]
  have h₂ : (max 1 gridBound)^d ≤ Q := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp
    rw [Real.logb_pow]
    exact hg
  let X := (2:ℝ)^(K*radius)
  have hqx : Q ≤ X := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (le_mul_of_one_le_right hk0 hr1)
  have hx : 2 ≤ X := hQ.trans hqx
  have hx0 : 0 ≤ X := hq.trans hqx
  have hx1 : 1 ≤ X := by linarith
  have hop : (1+(dim:ℝ)*M)^len * (max 1 gridBound)^(len*d) ≤ X := by
    rw [Nat.mul_comm len d,pow_mul,← mul_pow]
    refine (pow_le_pow_left₀ (by positivity)
      (mul_le_mul h₁ h₂ (by positivity) (by positivity)) len).trans ?_
    rw [← pow_succ,← pow_mul]
    change ((2:ℝ)^K)^(4*len) ≤ (2:ℝ)^(K*radius)
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (by simpa using hl) hk0)
  have hstation : (waves:ℝ) * (W * ((1+(dim:ℝ)*M)^len *
      (max 1 gridBound)^(len*d))) + C ≤ X^4 := by
    refine (add_le_add (mul_le_mul (hwaves.trans hqx)
      (mul_le_mul (hW.trans hqx) hop (by positivity) hx0)
      (by positivity) hx0) (hC.trans hqx)).trans ?_
    have h3 : X ≤ X^3 := by
      simpa using pow_le_pow_right₀ hx1 (show 1 ≤ (3:ℕ) by decide)
    nlinarith only [h3,mul_le_mul_of_nonneg_right hx (pow_nonneg hx0 3)]
  have arch : Real.logb 2 (max 1 ((dim:ℝ)^(n+1) * D^2 *
      ((waves:ℝ) * (W * ((1 + (dim:ℝ)*M)^len * (max 1 gridBound)^(len*d))) + C)^n))
      ≤ (K*radius)*(5*(n:ℝ)+3) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mpr
    have eq : (2:ℝ)^((K*radius)*(5*(n:ℝ)+3)) = X^(5*n+3) := by
      unfold X
      rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
      push_cast <;> rfl
    rw [eq]
    refine max_le (one_le_pow₀ hx1) ?_
    refine (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by positivity) (hdim.trans hqx) _)
      (pow_le_pow_left₀ hd (hD.trans hqx) _) (by positivity) (by positivity))
      (pow_le_pow_left₀ (by positivity) hstation _) (by positivity) (by positivity)).trans ?_
    rw [← pow_mul,← pow_add,← pow_add]
    exact le_of_eq (congrArg (fun e : ℕ => X^e) (by omega))
  have hpow : normalizedLogNorm (T^len) = (len:ℝ)*normalizedLogNorm T := by
    unfold normalizedLogNorm
    rw [map_pow,Nat.cast_pow,Real.log_pow,mul_div_assoc]
  have hl' : (len:ℝ) ≤ radius := by linarith
  rw [hpow,Real.rpow_add hr0,← mul_assoc P,show radius^(3:ℝ) = radius^3 by norm_cast]
  refine (add_le_add (le_refl _) arch).trans ?_
  calc
    _ = 2*(normalizedLogNorm R / Real.log 2) +
        (n:ℝ)*(2*(normalizedLogNorm R / Real.log 2) + (len:ℝ)*(normalizedLogNorm T / Real.log 2)) +
        (K*radius)*(5*(n:ℝ)+3) := by ring
    _ ≤ 2*K + radius*(2*K + radius*K) + (K*radius)*(5*radius+3) := by
      refine add_le_add (add_le_add (by linarith only [hR])
        (mul_le_mul_of_nonneg_left (add_le_add (by linarith only [hR])
          ((mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg len)).trans
            (mul_le_mul_of_nonneg_right hl' hk0))) (Nat.cast_nonneg n) |>.trans
          (mul_le_mul_of_nonneg_right hn (by positivity)))) ?_
      exact mul_le_mul_of_nonneg_left (by linarith only [hn]) (by positivity)
    _ = K*(2 + 5*radius + 6*radius^2) := by ring
    _ ≤ K * radius^3 := by
      apply mul_le_mul_of_nonneg_left _ hk0
      nlinarith only [hr,mul_le_mul_of_nonneg_right hr (sq_nonneg radius),
        mul_le_mul_of_nonneg_right hr hr0.le]

#print axioms secondOrbitBudgetN6
end Q484.Unnumbered20
