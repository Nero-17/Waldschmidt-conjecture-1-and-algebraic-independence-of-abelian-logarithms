import Q484.OneEquation.AllPrimesOneEquation

namespace Q484.OneEquation
open Q484.General Q484.Readout MvPolynomial

/-- The same rational form and polynomial work on every grid. The scalar
normalizing the readout is chosen before the grid or its point. -/
theorem fixed_readout_on_all_grids
    {ι F : Type} [Field F] [Algebra F ℂ] [Fintype ι] [DecidableEq ι]
    {k d : ℕ} (K : Matrix (Fin d) (Fin d) (MvPolynomial ι F))
    (e : Fin d → F) (D : Matrix (Fin d) (Fin d) ℂ)
    (f : MvPolynomial ι F) (c : (Fin k → Fin d) → ℚ)
    (β : ℂ) (hβ : β ≠ 0)
    (read : ∀ z, continuousRationalFunctional ℂ c
      (polynomialSample k K e (algebraMap F ℂ) D z) =
        β * eval₂Hom (algebraMap F ℂ) z f) :
    ∃ a : ℂ, a * β = 1 ∧
      ∀ (I : Type) (grid : I → ι → ℂ) (i : I),
        a * continuousRationalFunctional ℂ c
          (polynomialSample k K e (algebraMap F ℂ) D (grid i)) =
            eval₂Hom (algebraMap F ℂ) (grid i) f ∧
        (continuousRationalFunctional ℂ c
          (polynomialSample k K e (algebraMap F ℂ) D (grid i)) = 0 ↔
            eval₂Hom (algebraMap F ℂ) (grid i) f = 0) := by
  refine ⟨β⁻¹, inv_mul_cancel₀ hβ, ?_⟩
  intro I grid i
  rw [read, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
  simp [hβ]

end Q484.OneEquation
