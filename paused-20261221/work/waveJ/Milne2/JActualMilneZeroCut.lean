import Q484.PositiveSection.Character
import Q484.PositiveSection.Tensor
import Q484.PositiveSection.Affine
open scoped TensorProduct
namespace Q484.PositiveSection

theorem milneZeroCharacterCut {F B I J V G : Type} [Field F] [Algebra F ℂ]
    [CommRing B] [Algebra F B] [Fintype I] [Fintype J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup G]
    (coord : I → B) (e : (J → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (surj : Function.Surjective exp)
    (ker : ∀ z : J → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (liftPoint : (B →ₐ[F] ℂ) → G) (M g c : ℕ)
    (η D L : ℝ) (hη : 0 < η) (hD : 0 ≤ D) (hL : 1 ≤ L) (hM : 1 ≤ (M : ℝ)) :
    let growth := Real.exp (D * L * (η ^ c)⁻¹)
    ∃ (cut v : (B →ₐ[F] ℂ) → ℂ) (W Z U₀ : ℝ),
      0 ≤ W ∧ W ≤ 1 * η⁻¹ * (2 * η) ^ M * growth ∧
      Z ≤ (Real.sqrt (1 * M))⁻¹ * W ∧
      (∀ φ, 4 * η ≤ ‖frame coord φ‖ → ‖v φ‖ ≤ 1 * (M : ℝ) ^ g * Z) ∧
      U₀ ≤ 1 * growth ∧
      (∀ φ, 2 * η ≤ ‖frame coord φ‖ → cut φ = 1) ∧
      ∃ a : B ⊗[F] ℂ,
        (∀ φ, chartEval φ a * frame coord φ ^ M =
          cut φ * character e exp 0 (liftPoint φ) * frame coord φ ^ M - v φ) ∧
        ∀ φ, ‖chartEval φ a * frame coord φ ^ M‖ ≤ 1 * (M : ℝ) ^ g * (U₀ + Z) := by
  intro growth
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hg : 1 ≤ growth := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨fun _ => 1,fun _ => 0,0,0,1,le_rfl,?_,?_,?_,?_,?_,1,?_,?_⟩
  · have hg' := zero_le_one.trans hg
    positivity
  · simp
  · intro φ _
    simp
  · simpa using hg
  · intro φ _
    rfl
  · intro φ
    obtain ⟨w,hw⟩ := surj (liftPoint φ)
    obtain ⟨z,hz⟩ := e.surjective w
    rw [← hw,← hz,character_exp e exp ker]
    simp [phase]
  · intro φ
    have hs : (1 : ℝ) ≤ Real.sqrt (1 + ∑ i, ‖φ (coord i)‖ ^ 2) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
        (le_add_of_nonneg_right (Finset.sum_nonneg (s := Finset.univ)
          (fun i _ => sq_nonneg ‖φ (coord i)‖)) : (1 : ℝ) ≤ 1 + ∑ i, ‖φ (coord i)‖ ^ 2)
    have hf : ‖frame coord φ‖ ≤ 1 := by
      unfold frame
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hs
    simp only [map_one,one_mul,add_zero,mul_one,norm_pow]
    exact (pow_le_one₀ (norm_nonneg _) hf).trans (one_le_pow₀ hM)

end Q484.PositiveSection
