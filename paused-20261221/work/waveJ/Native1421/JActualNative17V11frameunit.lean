import JActualNative17V11frame
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
theorem hpRegularFrame_units17 (P : PowerSeries K) (e : K → K)
    (he : e 0 = 1) (hP : constantCoeff P = 1) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n)
    (z t q : K) (hz : B * ‖z‖ < 1) (hq : B * ‖q‖ < 1)
    (hex : e (-t*q) ≠ 0) :
    hValue P z ≠ 0 ∧ hValue P q ≠ 0 ∧ hValue P (z+q) ≠ 0 ∧
    hpRegularFrame (hValue P) e z t q ≠ 0 ∧
    hpRegularFrame (hValue P) e 0 0 q = 1 ∧
    ∀ s : K, z ≠ 0 → z+q ≠ 0 → q ≠ 0 → s ≠ 0 →
      q/s * (z/(z+q) * (s/q * ((z+q)/z) *
        (hValue P (z+q) / (hValue P z * hValue P q)) * e (-t*q))) =
        hpRegularFrame (hValue P) e z t q := by
  have hzq : B * ‖z+q‖ < 1 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (IsUltrametricDist.norm_add_le_max z q) hb)
    rcases le_total ‖z‖ ‖q‖ with hl | hl
    · rwa [max_eq_right hl]
    · rwa [max_eq_left hl]
  have hn : ∀ x : K, B * ‖x‖ < 1 → hValue P x ≠ 0 :=
    fun _ hx => (hValue_unit hP h hb hx).1
  refine ⟨hn z hz, hn q hq, hn _ hzq, ?_, hpRegularFrame_origin P e he hP hb h q hq, ?_⟩
  · exact mul_ne_zero (div_ne_zero (hn _ hzq) (mul_ne_zero (hn z hz) (hn q hq))) hex
  · exact fun s => hpRegularFrame_cancel (hValue P) e z t q s
#print axioms hpRegularFrame_units17
end Q484.Native1421
