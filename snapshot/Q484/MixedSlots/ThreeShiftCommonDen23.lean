import Q484.Smooth.Principal

namespace Q484.MixedSlots
open Q484.Smooth
open scoped NumberField

theorem threeShiftCommonDen23 {F I R W : Type} [Field F] [NumberField F]
    [Fintype I] (left : R → W → Matrix I I F) (corr : Matrix I I F)
    (J s b a N D M c : ℕ) (hs : 0 < s) (hb : 0 < b) (ha : 0 < a)
    (hN : 0 < N) (hc : 0 < c) :
    let d := J.factorial * s^J * b * (a * (12*N^4))^(D + J*(2+M))
    let den := Ideal.span {((d*c : ℕ) : 𝓞 F)}
    (∀ r w i t, IsIntegral ℤ ((d:F) * left r w i t)) →
    (∀ t j, IsIntegral ℤ ((c:F) * corr t j)) →
    den ≠ ⊥ ∧ normalizedLogNorm den = Real.log (d:ℝ) + Real.log (c:ℝ) ∧
      ∀ r w i j, IdealClears den ((left r w * corr) i j) := by
  intro d den hl hr
  have hd : 0 < d := by
    have hf := Nat.factorial_pos J
    unfold d
    positivity
  refine ⟨natCast_span_ne_bot (Nat.mul_pos hd hc), ?_, ?_⟩
  · unfold den
    rw [normalizedLogNorm_natCast, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  · intro r w i j
    rw [Matrix.mul_apply]
    apply IdealClears.sum
    intro t _
    unfold den
    apply idealClears_natCast
    rw [Nat.cast_mul, mul_mul_mul_comm]
    exact (integralClosure ℤ F).toSubring.mul_mem (hl r w i t) (hr t j)

#print axioms threeShiftCommonDen23
end Q484.MixedSlots