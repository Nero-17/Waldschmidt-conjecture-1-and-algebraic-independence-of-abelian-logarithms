import JActualTowerRepresentatives
namespace Q484.OnePlaceFull
open Q484.Criterion Module
open scoped Classical

theorem tower1431Representatives {B F I : Type} [Field B] [NumberField B]
    [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F] [Algebra B ℂ]
    (b : B) (hb : b ^ 2 = -1)
    {K : Type} [Field K] [NumberField K] [Algebra K F]
    (P : I → (F →ₐ[ℚ] ℂ) → Prop)
    (node : ∀ i (ψ : K →+* ℂ) (φ : F →ₐ[B] ℂ),
      (∀ z, φ (algebraMap K F z) = ψ z) → P i (φ.restrictScalars ℚ)) :
    ∃ R : Finset (F →ₐ[ℚ] ℂ), R ⊆ fixedSet B F ∧
      (∀ σ ∈ R, conjEmbedding σ ∉ R) ∧ fixedSet B F ⊆ paired R ∧
      (2 * (R.card : ℝ)) / (finrank ℚ F : ℝ) = 2 / (finrank ℚ B : ℝ) ∧
      ∀ i σ, σ ∈ R → P i σ := by
  refine actualTowerRepresentatives b ?_ P ?_
  · intro h
    have him := congrArg Complex.im h
    change -(algebraMap B ℂ b).im = (algebraMap B ℂ b).im at him
    have hi : (algebraMap B ℂ b).im = 0 := by linarith
    have hs : (algebraMap B ℂ b) ^ 2 = -1 := by
      rw [← map_pow, hb, map_neg, map_one]
    have hr := congrArg Complex.re hs
    simp only [pow_two, Complex.mul_re, hi, zero_mul, sub_zero,
      Complex.neg_re, Complex.one_re] at hr
    nlinarith [sq_nonneg (algebraMap B ℂ b).re]
  · intro i φ
    exact node i (φ.toRingHom.comp (algebraMap K F)) φ (fun _ => rfl)

#print axioms tower1431Representatives
end Q484.OnePlaceFull
