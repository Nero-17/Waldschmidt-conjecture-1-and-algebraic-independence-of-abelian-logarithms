import JActualNative17V11frameunit
import JActualNative17V11division
namespace Q484.Native1421
open Q484.HeightGrid PowerSeries
theorem hpSectionRatio17 {K : Type} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K]
    (P : PowerSeries K) (e : K → K) (U : Set K)
    (he : e 0 = 1) (hP : constantCoeff P = 1) {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y)
    (N m a : ℕ) (hN : 0 < N) (z g q ρ : K)
    (hz : B * ‖z‖ < 1) (hq : B * ‖q‖ < 1)
    (hρ : ρ ^ N = 1)
    (hd : ∀ k : ℕ, k ≤ N → k • ((m:K) * (a / (N:K)) * g) ∈ U)
    (hex : e (-((m:K) * (a / (N:K)) * g) * q) ≠ 0) :
    let t := (m:K) * (a / (N:K)) * g
    let F := hpRegularFrame (hValue P) e z t q
    F ≠ 0 ∧ ∀ ξ : K, ξ ^ N = 1 →
      (ξ * ρ * e t * F / F) ^ N = e ((m:K) * a * g) := by
  have hn : (N:K) ≠ 0 := by exact_mod_cast hN.ne'
  have clear : N • ((m:K) * (a / (N:K)) * g) = (m:K) * a * g := by
    rw [nsmul_eq_mul]
    field_simp
  have hf := (hpRegularFrame_units17 P e he hP hb h z _ q hz hq hex).2.2.2.1
  refine ⟨hf, ?_⟩
  intro ξ hξ
  rw [mul_div_cancel_right₀ _ hf, mul_pow, mul_pow, hξ, hρ, one_mul, one_mul,
    ← hpLocal_power U e he hmul _ N hd, clear]
#print axioms hpSectionRatio17
end Q484.Native1421
