import Q484.HeightComplex.FactorModeSplit

namespace Q484.Height.ComplexFactor
open Q484.CompareFull
noncomputable section
variable {d m : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (w : BoundedFrequency d m)
  {I : Type} {K : I → Type} (e : Option ((I × Fin 2) ⊕ Sigma K) ≃ Fin d)

theorem mode_period_all (hM : IsUnit M.det) (i : I)
    (Λ η : ℤ × ℤ →+ ℂ)
    (hc : ∀ (r : Fin 2) (j : Fin d),
      M j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η (if r = 0 then (1,0) else (0,1)) else 0))
    (v : ℤ × ℤ) :
    Complex.exp (modeA M w e i * Λ v + modeB M w e i * η v) = 1 := by
  have h (r : Fin 2) :
      Complex.exp (modeA M w e i * Λ (if r = 0 then (1,0) else (0,1)) +
        modeB M w e i * η (if r = 0 then (1,0) else (0,1))) = 1 :=
    modeCoeff_period M w hM (e (some (.inl (i,0)))) (e (some (.inl (i,1))))
      (e (some (.inl (i,r)))) _ _ (hc r)
  have h₀ := h 0
  have h₁ := h 1
  norm_num at h₀ h₁
  obtain ⟨a,b⟩ := v
  have vec : ((a,b) : ℤ × ℤ) = a • ((1,0) : ℤ × ℤ) + b • ((0,1) : ℤ × ℤ) := by
    ext <;> simp
  rw [vec]
  simp only [map_add, map_zsmul]
  simp only [zsmul_eq_mul]
  rw [show modeA M w e i * ((a : ℂ) * Λ (1,0) + (b : ℂ) * Λ (0,1)) +
       modeB M w e i * ((a : ℂ) * η (1,0) + (b : ℂ) * η (0,1)) =
       a * (modeA M w e i * Λ (1,0) + modeB M w e i * η (1,0)) +
       b * (modeA M w e i * Λ (0,1) + modeB M w e i * η (0,1)) by ring,
    Complex.exp_add, Complex.exp_int_mul, Complex.exp_int_mul, h₀, h₁, one_zpow,
    one_zpow, one_mul]

end
end Q484.Height.ComplexFactor

