import Q484.SignedFull.DirectPsiRowM
namespace Q484.CompareFull.Split
open Q484.Scales Filter

noncomputable def chosenActualIdx (r m d : ℕ) :
    Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × Fin ⌈(X m)^3⌉₊ × Fin d :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)

theorem chosenActualThresholds {m Δ : ℕ → ℕ} (scale : PaperScale m Δ)
    {u₀ v₀ : ℕ} {Cside C₁ E budget α : ℝ}
    (hs : ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside) (hc : ((u₀+50:ℕ):ℝ) ≤ C₁)
    (hl : max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ))
    (hm : ∀ᶠ t in atTop, (m t : ℝ) * (Δ t : ℝ) ^ (2 * α) *
      smoothR (m t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (m t : ℝ) ^ 2) :
    ∀ᶠ t in atTop, ∀ P : ℝ, (m t:ℝ) ≤ P → P ≤ precision α (m t) (Δ t) →
    (m t:ℝ) ≤ P ∧ P*(smoothR (m t))^(u₀+v₀+v₀+50) ≤ (m t:ℝ)^2 ∧
    ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside ∧ ((u₀+50:ℕ):ℝ) ≤ C₁ ∧
    max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) := by
  filter_upwards [hm] with t ht
  intro P hp hP
  rw [Real.rpow_natCast] at ht
  exact ⟨hp, (mul_le_mul_of_nonneg_right hP (pow_nonneg (smoothR_pos (m t)).le _)).trans ht,
    hs,hc,hl⟩

#print axioms chosenActualThresholds
end Q484.CompareFull.Split

