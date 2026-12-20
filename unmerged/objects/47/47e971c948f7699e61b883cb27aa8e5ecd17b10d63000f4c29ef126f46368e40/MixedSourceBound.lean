import Q484.ChartPhysical.MixedDirectionsBlock
import Q484.PositiveSection.Growth

namespace Q484.ChartPhysical
open Q484.PositiveSection Q484.ReceivingFull
open scoped Classical
noncomputable section
variable {n dim l : ℕ} {T : Type} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem mixedSourceBound (e : Fin dim ≃ Fin n ⊕ T)
    (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    (basis : (Fin n → ℂ) ≃ₗ[ℂ] V) (U : V) :
    ∃ G : ℝ, 1 ≤ G ∧ ∀ {B : Type*} [AddCommGroup B] (exp : V →+ B),
      (∀ z : Fin n → ℂ, exp (basis z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a) →
      ∀ (m : ℝ), 0 ≤ m → ∀ (freq : Option (Fin dim) → Fin n → ℤ),
      (∀ j i, ‖(freq j i : ℂ)‖ ≤ m) → ∀ (x : Fin l → ℂ), ‖x‖ ≤ 2 →
      ‖∏ j, character basis exp (freq j) (exp (basis (x ∘ mixedBlock e h j) +
        if j = none then x (h.symm (.inl ())) • U else 0))‖ ≤ Real.exp (G * m) := by
  let C := 2 + 2 * ‖basis.symm U‖
  let D := ‖(2 * Real.pi * Complex.I : ℂ)‖ * Fintype.card (Fin n) * C
  refine ⟨max 1 ((Fintype.card (Option (Fin dim)) : ℝ) * D), le_max_left _ _, ?_⟩
  intro B _ exp ker m hm freq hf x hx
  rw [norm_prod]
  refine le_trans (b := ∏ _j : Option (Fin dim), Real.exp (D * m))
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) ?_
  · intro j _
    let z := (x ∘ mixedBlock e h j) +
      if j = none then x (h.symm (.inl ())) • basis.symm U else 0
    have hz : basis z = basis (x ∘ mixedBlock e h j) +
        if j = none then x (h.symm (.inl ())) • U else 0 := by
      unfold z
      split <;> simp
    have hb (i : Fin n) : ‖(1 : ℂ) ^ (0 : ℕ) * z i‖ ≤ C := by
      rw [pow_zero, one_mul]
      unfold z
      rw [Pi.add_apply]
      refine (norm_add_le _ _).trans (add_le_add ((norm_le_pi_norm x _).trans hx) ?_)
      split
      · rw [Pi.smul_apply, norm_smul]
        exact mul_le_mul ((norm_le_pi_norm x _).trans hx) (norm_le_pi_norm _ i)
          (norm_nonneg _) (by norm_num)
      · simp only [Pi.zero_apply, norm_zero]
        positivity
    simpa only [D, one_pow, inv_one, mul_one] using
      character_bound basis exp ker (freq j) (d := 0) hm (show 0 ≤ C by unfold C; positivity)
        (show (0 : ℝ) < 1 by norm_num) (hf j) (h := 1) (by simp) z (congrArg exp hz) hb
  · rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul, ← mul_assoc]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)

#print axioms mixedSourceBound
end
end Q484.ChartPhysical


