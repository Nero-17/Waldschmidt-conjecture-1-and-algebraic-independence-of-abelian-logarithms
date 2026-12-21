import Q484.MixedSlots.ThreeShiftCommonDen23
import Q484.MixedSlots.ThreeGridZeroWholeRawN7

namespace Q484.MixedSlots
open Q484.Smooth
open scoped NumberField

theorem threeShiftRawDen23 {K I Ω V : Type} [Field K] [NumberField K] [Fintype I]
    (raw : Ω → Matrix I I (MvPolynomial V K)) (corr : Matrix I I K)
    (d c : ℕ) (hd : 0 < d) (hc : 0 < c)
    (clear : ∀ t i j m, IdealClears (Ideal.span {(d : 𝓞 K)}) ((raw t i j).coeff m))
    (right : ∀ t j, IsIntegral ℤ ((c : K) * corr t j)) :
    let den := Ideal.span {((d*c : ℕ) : 𝓞 K)}
    den ≠ ⊥ ∧ normalizedLogNorm den = Real.log (d:ℝ) + Real.log (c:ℝ) ∧
      ∀ (t : Ω) (m : V →₀ ℕ) (i j : I),
        IdealClears den ((Matrix.of (fun a b => (raw t a b).coeff m) * corr) i j) := by
  intro den
  refine ⟨natCast_span_ne_bot (Nat.mul_pos hd hc), ?_, ?_⟩
  · unfold den
    rw [normalizedLogNorm_natCast, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  · intro t m i j
    rw [Matrix.mul_apply]
    apply IdealClears.sum
    intro k _
    unfold den
    rw [Nat.cast_mul, ← Ideal.span_singleton_mul_span_singleton]
    exact (clear t i k m).mul (idealClears_natCast (right k j))

#print axioms threeShiftRawDen23
end Q484.MixedSlots
