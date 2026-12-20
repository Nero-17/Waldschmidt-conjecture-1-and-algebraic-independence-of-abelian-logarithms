import Q484.HeightDisk.LongEquation
import Q484.HeightDisk.YSeries
import Q484.HeightGrid.HValue

namespace Q484.HeightDisk
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CharZero K]

private theorem reflectEuler (F : PowerSeries K) :
    rescale (-1 : K) (X * derivative F) = X * derivative (rescale (-1 : K) F) := by
  ext n
  rw [coeff_rescale]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul,coeff_succ_X_mul,coeff_derivative,coeff_derivative,coeff_rescale]
    ring

private theorem reflectValue (F : PowerSeries K) (h : rescale (-1 : K) F = F) (q : K) :
    hValue F (-q) = hValue F q := by
  apply tsum_congr
  intro n
  have hn := congrArg (coeff n) h
  rw [coeff_rescale] at hn
  rw [← neg_one_mul q, mul_pow]
  linear_combination q^n * hn

theorem longX_reflect (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) :
    rescale (-1 : K) (longX W⁻¹ T E.b₂) = longX W⁻¹ T E.b₂ := by
  let F := longX W⁻¹ T E.b₂
  obtain ⟨hc,he⟩ := longX_equation E W T hw hflow
  have hc' (a : K) : rescale (-1 : K) (C a) = C a := by
    ext n
    cases n <;> simp [coeff_rescale]
  have hx : rescale (-1 : K) X = -X := by
    ext n
    rw [coeff_rescale,map_neg,coeff_X]
    split_ifs with hn <;> simp [hn]
  have hf : rescale (-1 : K) F = F := by
    refine Q484.Height.normalizedX_unique _ _ _ _ ?_ hc ?_ he
    · rw [← coeff_zero_eq_constantCoeff,coeff_rescale,pow_zero,one_mul,coeff_zero_eq_constantCoeff]
      exact hc
    · have h := congrArg (rescale (-1 : K)) he
      rw [map_pow,map_sub,reflectEuler,map_mul,map_ofNat,map_sub,map_sub,map_mul,
        map_ofNat,map_pow,map_mul,map_mul,hc',map_pow,hx,map_mul,hc',map_pow,hx] at h
      rw [show (-X : PowerSeries K)^4 = X^4 by ring, show (-X : PowerSeries K)^6 = X^6 by ring] at h; exact h
  exact hf

theorem shortNeg (E : WeierstrassCurve K) (W T : PowerSeries K)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = subst (X*T) (longField E W)) (q : K) :
    let F := longX W⁻¹ T E.b₂
    hValue F (-q) / (-q)^2 = hValue F q / q^2 ∧
    -2*hValue (ySeries F) (-q) / (-q)^3 = -(-2*hValue (ySeries F) q / q^3) := by
  let F := longX W⁻¹ T E.b₂
  have hf : rescale (-1 : K) F = F := longX_reflect E W T hw hflow
  have hc' (a : K) : rescale (-1 : K) (C a) = C a := by
    ext n
    cases n <;> simp [coeff_rescale]
  have hy : rescale (-1 : K) (ySeries F) = ySeries F := by
    rw [ySeries,map_sub,map_mul,reflectEuler,hf,hc']
  change hValue F (-q) / (-q)^2 = hValue F q / q^2 ∧
    -2*hValue (ySeries F) (-q) / (-q)^3 = -(-2*hValue (ySeries F) q / q^3)
  rw [reflectValue F hf, reflectValue _ hy]
  constructor <;> ring

#print axioms shortNeg
end Q484.HeightDisk




