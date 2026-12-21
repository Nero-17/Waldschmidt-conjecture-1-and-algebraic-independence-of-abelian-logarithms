import Q484.MixedSlots.ThreeGridZeroTrimLocalN7

namespace Q484.Crystal.NeroFirstCopy

theorem threeGridZeroOriginalNormN7 {V Ω I K : Type} [Field K]
    {E : V → Type} [∀ v, NormedField (E v)]
    (embed : ∀ v, K →+* E v) (left : Ω → Matrix I I K)
    (original sample : ∀ v, Ω → Matrix I I (E v))
    (bad : V → Ω → I → Prop) {H : ℝ}
    (keep : ∀ v u i, ¬ bad v u i → ∀ j, original v u i j = embed v (left u i j))
    (drop : ∀ v u i, bad v u i → ∀ j, original v u i j = sample v u i j)
    (hnorm : ∀ v u i j, ‖embed v (left u i j)‖ ≤ (2:ℝ)^H)
    (caps : ∀ v u i, bad v u i → ∀ j, ‖sample v u i j‖ ≤ (2:ℝ)^H) :
    ∀ v u i j, ‖original v u i j‖ ≤ (2:ℝ)^H := by
  intro v u i j
  by_cases hi : bad v u i
  · rw [drop v u i hi j]
    exact caps v u i hi j
  · rw [keep v u i hi j]
    exact hnorm v u i j

theorem threeGridZeroOriginalErrorN7 {V Ω I K : Type} [Field K]
    {E : V → Type} [∀ v, NormedField (E v)]
    (embed : ∀ v, K →+* E v) (left : Ω → Matrix I I K)
    (original sample : ∀ v, Ω → Matrix I I (E v))
    (bad : V → Ω → I → Prop) {scale : ℝ}
    (keep : ∀ v u i, ¬ bad v u i → ∀ j, original v u i j = embed v (left u i j))
    (drop : ∀ v u i, bad v u i → ∀ j, original v u i j = sample v u i j)
    (error : ∀ v u i, ¬ bad v u i → ∀ j,
      ‖embed v (left u i j) - sample v u i j‖ ≤ (2:ℝ)^(-40 * scale)) :
    ∀ v u i j, ‖(original v u - sample v u) i j‖ ≤ (2:ℝ)^(-40 * scale) := by
  intro v u i j
  rw [Matrix.sub_apply]
  by_cases hi : bad v u i
  · rw [drop v u i hi j, sub_self, norm_zero]
    positivity
  · rw [keep v u i hi j]
    exact error v u i hi j

#print axioms threeGridZeroOriginalNormN7
#print axioms threeGridZeroOriginalErrorN7
end Q484.Crystal.NeroFirstCopy
