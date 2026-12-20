import Q484.HeightDisk.LongEquation
import Q484.HeightDisk.WeightedSeries
namespace Q484.Signed.Direct
open PowerSeries Q484.HeightDisk
variable {K : Type} [Field K] [CharZero K]
set_option maxHeartbeats 1100000

private theorem psiEulerCoeff (P : PowerSeries K) (n : ℕ) :
    coeff n (X * derivative P) = (n:K) * coeff n P := by
  cases n with
  | zero => simp
  | succ i => rw [coeff_succ_X_mul,coeff_derivative,mul_comm,Nat.cast_succ]

theorem psiUnitX_rec (φ : K →+* ℂ) (F : PowerSeries K) (g₂ g₃ : K)
    (h0 : constantCoeff F = 1)
    (he : (X * derivative F - 2 * F)^2 = 4*F^3-C g₂*X^4*F-C g₃*X^6)
    (n : ℕ) (hn : 7 ≤ n) :
    let a := fun i => φ (coeff i F)
    ((n:ℂ)-6)*((n:ℂ)+1)*a n = 6*∑ k ∈ Finset.Ico 1 n, a k * a (n-k) := by
  intro a
  have hne : X * derivative F - 2 * F ≠ 0 := by
    intro hz
    have h := congrArg constantCoeff hz
    rw [map_sub,map_mul,constantCoeff_X,zero_mul,map_mul,map_ofNat,h0,mul_one,map_zero] at h
    exact (by norm_num : (0:K) - 2 ≠ 0) h
  have hy := weightedY F _ g₂ g₃ 1 hne (by simp) he
  rw [map_one,one_mul] at hy
  have ht := congrArg (coeff n) hy
  rw [map_sub,psiEulerCoeff,← map_ofNat (C : K →+* PowerSeries K) 3,coeff_C_mul,
    map_sub,psiEulerCoeff,← map_ofNat (C : K →+* PowerSeries K) 2,coeff_C_mul,
    map_sub,← map_ofNat (C : K →+* PowerSeries K) 6,coeff_C_mul,
    coeff_mul_C,coeff_C_mul,coeff_X_pow,if_neg (by omega),mul_zero,zero_mul,sub_zero,
    pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j F),Finset.sum_range_succ] at ht
  rw [← Finset.sum_range_add_sum_Ico (fun i => coeff i F * coeff (n-i) F)
    (show 1 ≤ n by omega),Finset.sum_range_one,Nat.sub_zero,Nat.sub_self,
    coeff_zero_eq_constantCoeff_apply,h0,one_mul,mul_one] at ht
  have hm := congrArg φ ht
  simp only [map_mul,map_sub,map_add,map_natCast,map_ofNat,map_sum] at hm
  unfold a
  linear_combination hm

#print axioms psiUnitX_rec
theorem psiLongX_rec {L : Type} [NormedField L] [CharZero L]
    (φ : L →+* ℂ) (E : WeierstrassCurve L) (W T : PowerSeries L)
    (hw : LongWEquation E W) (hflow : derivative (X*T) = subst (X*T) (longField E W))
    (n : ℕ) (hn : 7 ≤ n) :
    let a := fun i => φ (coeff i (longX W⁻¹ T E.b₂))
    ((n:ℂ)-6)*((n:ℂ)+1)*a n = 6*∑ k ∈ Finset.Ico 1 n, a k * a (n-k) := by
  obtain ⟨h0,he⟩ := longX_equation E W T hw hflow
  exact psiUnitX_rec φ _ _ _ h0 he n hn

#print axioms psiLongX_rec
end Q484.Signed.Direct




