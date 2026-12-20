import Q484.OnePlaceFull.FixedOperator
import Q484.OnePlaceFull.WeightedOperator

namespace Q484.Trace25
open Q484.OnePlaceFull Q484.Criterion Q484.Smooth Q484.Scales Module Filter
open scoped Classical

theorem exactProlongationWeight (B F : Type) [Field B] [NumberField B]
    [Algebra B ℂ] [Field F] [NumberField F] [Algebra B F] [FiniteDimensional B F]
    (sep : ∀ σ ∈ fixedSet B F, conjEmbedding σ ∉ fixedSet B F) :
    ((paired (fixedSet B F)).card : ℝ) / (finrank ℚ F : ℝ) =
      2 / (finrank ℚ B : ℝ) := by
  have hinj : Function.Injective (fun φ : F →ₐ[B] ℂ => φ.restrictScalars ℚ) := by
    intro φ ψ e
    exact AlgHom.ext fun y => DFunLike.congr_fun e y
  have hf : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (show 0 < finrank ℚ F from finrank_pos).ne'
  have hb : (finrank ℚ B : ℝ) ≠ 0 := by exact_mod_cast (show 0 < finrank ℚ B from finrank_pos).ne'
  rw [div_eq_div_iff hf hb, paired_card _ sep, fixedSet,
    Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card,
    ← finrank_mul_finrank ℚ B F, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem prolongationTests (B : Type) [Field B] [NumberField B] [Algebra B ℂ]
    (imag : B) (himag : imag^2 = -1) {M : ℕ → ℕ} (hm : Tendsto M atTop atTop) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra B F]
      [FiniteDimensional B F],
      (∀ σ ∈ fixedSet B F, conjEmbedding σ ∉ fixedSet B F) ∧
      smoothR (M j) ^ (-(1:ℝ)) * (finrank ℚ F : ℝ) ≤
        2 * ((fixedSet B F).card : ℝ) ∧
      ((paired (fixedSet B F)).card : ℝ) / (finrank ℚ F : ℝ) =
        2 / (finrank ℚ B : ℝ) := by
  filter_upwards [fixedRepresentativesEventually B imag himag hm] with j hj
  intro F _ _ _ _
  exact ⟨(hj F).1, (hj F).2, exactProlongationWeight B F (hj F).1⟩

#print axioms prolongationTests
#print axioms Q484.OnePlaceFull.fixedOperatorComparison
#print axioms Q484.OnePlaceFull.weightedOperatorComparison
end Q484.Trace25
