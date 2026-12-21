import JActualNative17HPFactor
import Q484.HeightGrid.HValueUnit
namespace Q484.Native1421
open PowerSeries Q484.HeightGrid
variable {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]

theorem hpSeries_disk (P Q : PowerSeries K)
    (hP : constantCoeff P = 1) (hQ : constantCoeff Q = 1)
    {B : ℝ} (hB : 0 ≤ B) (hp : ∀ n, ‖coeff n P‖ ≤ B^n)
    (hq : ∀ n, ‖coeff n Q‖ ≤ B^n) (q : K) (h : B * ‖q‖ < 1) :
    hValue (P*Q) q = hValue P q * hValue Q q ∧
    hValue P q ≠ 0 ∧ hValue Q q ≠ 0 ∧
    hValue (P*Q)⁻¹ q = (hValue P q * hValue Q q)⁻¹ ∧
    hValue (P*Q)⁻¹ q * hValue P q * hValue Q q = 1 := by
  obtain ⟨hm,hi⟩ := hpSeries_factor_bound P Q hP hQ hB hp hq
  have he := hValue_mul
    (hValue_summable (P := P) (A := 1) (fun n => by simpa using hp n) hB h)
    (hValue_summable (P := Q) (A := 1) (fun n => by simpa using hq n) hB h)
  obtain ⟨hne,hinv⟩ := hValue_unit (hpSeries_factor P Q hP hQ).1
    (fun n => ⟨hm n,hi n⟩) hB h
  rw [he] at hne hinv
  refine ⟨he,left_ne_zero_of_mul hne,right_ne_zero_of_mul hne,hinv,?_⟩
  rw [mul_assoc,hinv,inv_mul_cancel₀ hne]

#print axioms hpSeries_disk
end Q484.Native1421
