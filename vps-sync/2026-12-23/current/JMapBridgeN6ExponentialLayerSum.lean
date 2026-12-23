import Mathlib

namespace Q484.Readout

/- N6Jet 在单位环面上展开原函数的指数时调用 n6ExponentialLayerSum。
以实际有序词层实例化 I、A、B，用逐层乘积展开消去 hA、hB，
用单位环面的模长控制消去 hAB，u 与 R 取原函数值与其绝对主项和。 -/
theorem n6ExponentialLayerSum (I : ℕ → Type*) [∀ k, Fintype (I k)]
    (A : ∀ k, I k → ℂ) (B : ∀ k, I k → ℝ) (u : ℂ) (R : ℝ) (_hR : 0 ≤ R)
    (hA : ∀ k, ∑ i, A k i = u ^ k) (hB : ∀ k, ∑ i, B k i = R ^ k)
    (hAB : ∀ k i, ‖A k i‖ ≤ B k i) :
    Summable (fun s : Sigma I => B s.1 s.2 / (s.1.factorial : ℝ)) ∧
    Summable (fun s : Sigma I => ‖A s.1 s.2 / (s.1.factorial : ℂ)‖) ∧
    HasSum (fun s : Sigma I => A s.1 s.2 / (s.1.factorial : ℂ)) (Complex.exp u) := by
  have hb : Summable (fun s : Sigma I => B s.1 s.2 / (s.1.factorial : ℝ)) := by
    have pos (s : Sigma I) : 0 ≤ B s.1 s.2 / (s.1.factorial : ℝ) :=
      div_nonneg ((norm_nonneg _).trans (hAB s.1 s.2)) (Nat.cast_nonneg _)
    refine (summable_sigma_of_nonneg pos).2
      ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
    simp only [tsum_fintype, ← Finset.sum_div, hB]
    exact (NormedSpace.expSeries_div_hasSum_exp R).summable
  have ha : Summable (fun s : Sigma I => A s.1 s.2 / (s.1.factorial : ℂ)) := by
    refine Summable.of_norm_bounded hb ?_
    intro s
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hAB _ _) (Nat.cast_nonneg _)
  refine ⟨hb, ha.norm, ?_⟩
  have he : HasSum (fun k : ℕ => u ^ k / (k.factorial : ℂ)) (Complex.exp u) := by
    simpa only [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp u
  have eq := ha.tsum_sigma
  simp only [tsum_fintype, ← Finset.sum_div, hA] at eq
  rw [← eq.trans he.tsum_eq]
  exact ha.hasSum

#print axioms n6ExponentialLayerSum
end Q484.Readout
