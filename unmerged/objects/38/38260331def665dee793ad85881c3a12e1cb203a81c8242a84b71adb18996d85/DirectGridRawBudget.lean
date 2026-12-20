import Q484.SignedFull.DirectSampledOpsPair
namespace Q484.Signed.Direct
set_option maxHeartbeats 1200000

noncomputable def gridRawPrecision (height bits : ℝ) (t : ℕ) : ℝ :=
  max 0 ((height + ((t : ℝ)+1)*bits)/40)

theorem gridRawPrecision_nonneg (height bits : ℝ) (t : ℕ) :
    0 ≤ gridRawPrecision height bits t := le_max_left _ _

theorem gridRawError {M Bp R height bits P : ℝ} {p n t : ℕ}
    (hM : 0 ≤ M) (hw : 0 ≤ Bp) (hr : 0 ≤ R)
    (hs : R*(Bp*((2:ℝ)^M)^(p+1))^(n+2) ≤ (2:ℝ)^bits)
    (hp : gridRawPrecision height bits t ≤ P) :
    R*((Bp*((2:ℝ)^(-40*P)*((2:ℝ)^M)^p))*(Bp*((2:ℝ)^M)^(p+1))^(n+1))
      ≤ (2:ℝ)^(-(height+(t:ℝ)*bits)) := by
  have hd := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hM
  have he : ((2:ℝ)^M)^p ≤ ((2:ℝ)^M)^(p+1) :=
    pow_le_pow_right₀ hd (Nat.le_succ _)
  have hl : (height + ((t : ℝ)+1)*bits)/40 ≤ P :=
    (le_max_right _ _).trans hp
  calc
    _ ≤ R*((Bp*((2:ℝ)^(-40*P)*((2:ℝ)^M)^(p+1)))*(Bp*((2:ℝ)^M)^(p+1))^(n+1)) := by
      gcongr
    _ = (2:ℝ)^(-40*P)*(R*(Bp*((2:ℝ)^M)^(p+1))^(n+2)) := by
      rw [pow_succ _ (n+1)]
      ring
    _ ≤ (2:ℝ)^(-40*P)*(2:ℝ)^bits := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem gridRawSize (a w M : ℝ) (p n : ℕ) :
    (2:ℝ)^a*((2:ℝ)^w*((2:ℝ)^M)^(p+1))^(n+2) =
      (2:ℝ)^(a+(w+M*((p:ℝ)+1))*((n:ℝ)+2)) := by
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2) M,
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  push_cast
  rfl

#print axioms gridRawError
#print axioms gridRawSize
end Q484.Signed.Direct
