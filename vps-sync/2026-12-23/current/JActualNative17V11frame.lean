import Q484.HeightGrid.HValueUnit
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries
noncomputable section
variable {K : Type} [NormedField K] [CompleteSpace K]

def hpRegularFrame (S : K → K) (e : K → K) (z t q : K) : K :=
  S (z+q) / (S z * S q) * e (-t*q)

theorem hpRegularFrame_cancel (S e : K → K) (z t q s : K)
    (hz : z ≠ 0) (hzq : z+q ≠ 0) (hq : q ≠ 0) (hs : s ≠ 0) :
    q/s * (z/(z+q) * (s/q * ((z+q)/z) *
      (S (z+q) / (S z * S q)) * e (-t*q))) = hpRegularFrame S e z t q := by
  unfold hpRegularFrame
  have h : q/s * (z/(z+q) * (s/q * ((z+q)/z))) = 1 := by field_simp
  calc
    _ = (q/s * (z/(z+q) * (s/q * ((z+q)/z)))) *
      (S (z+q) / (S z * S q)) * e (-t*q) := by ring
    _ = _ := by rw [h,one_mul]

theorem hpRegularFrame_origin (P : PowerSeries K) (e : K → K)
    (he : e 0 = 1) (hP : constantCoeff P = 1)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n)
    (q : K) (hq : B * ‖q‖ < 1) :
    hpRegularFrame (hValue P) e 0 0 q = 1 := by
  have hq' := (hValue_unit hP h hb hq).1
  have hz : hValue P 0 = 1 := by
    unfold hValue
    rw [tsum_eq_single 0]
    · simp [coeff_zero_eq_constantCoeff,hP]
    · intro n hn
      simp [zero_pow hn]
  simp [hpRegularFrame,hz,he,hq']

#print axioms hpRegularFrame_cancel
#print axioms hpRegularFrame_origin
end
end Q484.Native1421
