import Q484.Crystal.ExceptionNeroFixedUnique

namespace Q484.Crystal.NeroFirstCopy

theorem fixedUniqueBdet {I : Type}
    (Λ : I → ℤ × ℤ → ℂ) (Λ' : I × Fin 4 → ℤ × ℤ → ℂ)
    (inj : ∀ i, Function.Injective (Λ i))
    (a : I × Fin 4 → ℂ) (ha : ∀ l, a l ≠ 0)
    (R₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℤ)
    (B₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (sc₀ : ∀ l, (R₀ l).map (Int.castRingHom ℚ) = (firstQuotientScale l.2 : ℚ) • B₀ l)
    (per₀ : ∀ l : I × Fin 4, ∀ x y : ℤ, a l * Λ l.1 (x,y) =
      Λ' l (R₀ l 0 0*x + R₀ l 0 1*y,R₀ l 1 0*x + R₀ l 1 1*y)) :
    ∀ l, (B₀ l).det ≠ 0 := by
  intro l h
  have hd : (R₀ l).det = 0 := by
    have hm : ((R₀ l).map (Int.castRingHom ℚ)).det = 0 := by
      rw [sc₀ l, Matrix.det_smul, h, mul_zero]
    rw [Matrix.det_fin_two] at hm ⊢
    change (R₀ l 0 0 : ℚ) * (R₀ l 1 1 : ℚ) - (R₀ l 0 1 : ℚ) * (R₀ l 1 0 : ℚ) = 0 at hm
    exact_mod_cast hm
  rw [Matrix.det_fin_two] at hd
  have ker (x y : ℤ) (hx : R₀ l 0 0*x + R₀ l 0 1*y = 0)
      (hy : R₀ l 1 0*x + R₀ l 1 1*y = 0) : (x,y) = (0,0) := by
    apply inj l.1
    apply mul_left_cancel₀ (ha l)
    rw [per₀ l x y, per₀ l 0 0, hx, hy]
    simp
  have h₁ := ker (R₀ l 1 1) (-R₀ l 1 0) (by linear_combination hd) (by ring)
  have h₂ := ker (-R₀ l 0 1) (R₀ l 0 0) (by ring) (by linear_combination hd)
  simp only [Prod.mk.injEq, neg_eq_zero] at h₁ h₂
  have he := ker 1 0 (by simp [h₂.2]) (by simp [h₁.2])
  simp at he

#print axioms fixedUniqueBdet
end Q484.Crystal.NeroFirstCopy
