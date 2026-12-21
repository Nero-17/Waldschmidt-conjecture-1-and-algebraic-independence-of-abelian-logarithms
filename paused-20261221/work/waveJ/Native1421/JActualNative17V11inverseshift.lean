import JActualNative17V11rootlabel
import JActualNative17V11sectionratio

namespace Q484.Native1421
open Q484.HeightGrid PowerSeries

theorem hpInverseShift17 {K I : Type} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K]
    {N : ℕ} [NeZero N] {ζ : K} (hζ : IsPrimitiveRoot ζ N)
    (ξ : I → K) (hξ : ∀ i, ξ i ^ N = 1) :
    ∃ δ : I → ZMod N, (∀ i, rootLabel ζ (δ i) = ξ i) ∧
      ∀ (a : ℤ) (W : I → ZMod N) (i : I),
      rootLabel ζ ((W + (a : ZMod N) • δ) i) = rootLabel ζ (W i) * ξ i ^ a ∧
      (∀ y : K, rootLabel ζ ((W + (a : ZMod N) • δ) i) *
        ((ξ i ^ a)⁻¹ * y) = rootLabel ζ (W i) * y) ∧
      ∀ (P : PowerSeries K) (e : K → K) (U : Set K),
      e 0 = 1 → constantCoeff P = 1 → ∀ B : ℝ, 0 ≤ B →
      (∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n) →
      (∀ x ∈ U, ∀ y ∈ U, x + y ∈ U → e (x+y) = e x * e y) →
      ∀ (m b : ℕ) (z g q : K), B * ‖z‖ < 1 → B * ‖q‖ < 1 →
      (∀ k : ℕ, k ≤ N → k • ((m:K) * (b / (N:K)) * g) ∈ U) →
      e (-((m:K) * (b / (N:K)) * g) * q) ≠ 0 →
      let t := (m:K) * (b / (N:K)) * g
      let F := hpRegularFrame (hValue P) e z t q
      F ≠ 0 ∧ (rootLabel ζ ((W + (a : ZMod N) • δ) i) *
        ((ξ i ^ a)⁻¹ * (e t * F)) / F) ^ N = e ((m:K) * b * g) := by
  obtain ⟨δ, hd, hchange⟩ := rootLabel_coordinate_relabel hζ ξ hξ
  refine ⟨δ, hd, ?_⟩
  intro a W i
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hxi : ξ i ≠ 0 := by
    intro hz
    have heq := hξ i
    rw [hz, zero_pow hN.ne'] at heq
    exact zero_ne_one heq
  have hcancel (y : K) : rootLabel ζ ((W + (a : ZMod N) • δ) i) *
      ((ξ i ^ a)⁻¹ * y) = rootLabel ζ (W i) * y := by
    rw [hchange a W i, mul_assoc, ← mul_assoc (ξ i ^ a),
      mul_inv_cancel₀ (zpow_ne_zero a hxi), one_mul]
  refine ⟨hchange a W i, hcancel, ?_⟩
  intro P e U he hP B hb h hmul m b z g q hz hq hdisk hex
  have hρ : rootLabel ζ (W i) ^ N = 1 := by
    unfold rootLabel
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  obtain ⟨hf, hratio⟩ := hpSectionRatio17 P e U he hP hb h hmul
    N m b hN z g q (rootLabel ζ (W i)) hz hq hρ hdisk hex
  refine ⟨hf, ?_⟩
  rw [hcancel]
  simpa only [one_mul, mul_assoc] using hratio 1 (one_pow N)

#print axioms hpInverseShift17
end Q484.Native1421
