import Q484.QuantFull.PureReceive
namespace Q484.Mixed
open MvPolynomial Q484.QuantTheta
open scoped Classical
theorem chosen_append_column {d : ℕ} {F L V : Type} [Field F] [NormedField L] [CharZero L] [IsUltrametricDist L]
    (embed : F →+* L) (point : V → L)
    (a t : (Fin d → ℕ) → F) (P : (Fin d → ℕ) → MvPolynomial V F)
    {ε H B : ℝ} {J : ℕ} (he : ε ≤ H)
    (ht : ∀ i, (∑ k, i k) ≤ J → ‖embed (t i)‖ ≤ B) :
    let φ := (eval point).comp (MvPolynomial.map embed)
    (∀ j, (∑ i, j i) ≤ J → ‖embed (a j) - φ (P j)‖ ≤ ε ∧ ‖embed (a j)‖ ≤ H) →
    ∀ j, (∑ i, j i) ≤ J →
      ‖embed (jetConvolution a t j) -
        φ (jetConvolution P (fun i => C (t i)) j)‖ ≤ ε * B ∧
      ‖embed (jetConvolution a t j)‖ ≤ H * B := by
  intro φ ha j hj
  have hh (k) (hk : (∑ i, k i) ≤ J) : ‖embed (a k) - φ (P k)‖ ≤ ε ∧ ‖φ (P k)‖ ≤ H := by
    refine ⟨(ha k hk).1,?_⟩
    have diff : ‖φ (P k) - embed (a k)‖ ≤ H := by
      rw [norm_sub_rev]
      exact (ha k hk).1.trans he
    simpa only [sub_add_cancel] using
      (IsUltrametricDist.norm_add_le_max (φ (P k) - embed (a k)) (embed (a k))).trans
        (max_le diff (ha k hk).2)
  obtain ⟨h₁,h₂⟩ := constantJetReceive embed point a t P ht hh j hj
  refine ⟨h₁,?_⟩
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right he ((norm_nonneg _).trans (ht j hj)))
  simpa only [sub_add_cancel] using
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h₃ h₂)
#print axioms chosen_append_column
end Q484.Mixed
