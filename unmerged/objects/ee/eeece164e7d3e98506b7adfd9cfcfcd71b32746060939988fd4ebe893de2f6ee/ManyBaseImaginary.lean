import Q484.Readout.Imaginary

namespace Q484.JointCrystal
open Q484.Readout
variable {K M : Type} [Field K] [Field M] [Algebra ℚ K] [Algebra ℚ M]
  [Algebra K M] [IsScalarTower ℚ K M]

theorem many_base_imaginary (τ : M →ₐ[ℚ] ℂ) (h : ∃ i : K, i^2 = -1) :
    ∃ i : K, τ (algebraMap K M i) = Complex.I := by
  obtain ⟨i,_,hi⟩ := choose_imaginary (τ.comp (IsScalarTower.toAlgHom ℚ K M)) h
  exact ⟨i,hi⟩

theorem many_base_imaginary_iff (τ : M →ₐ[ℚ] ℂ) :
    (∃ i : K, τ (algebraMap K M i) = Complex.I) ↔ ∃ i : K, i^2 = -1 := by
  refine ⟨?_,many_base_imaginary τ⟩
  rintro ⟨i,hi⟩
  refine ⟨i, (algebraMap K M).injective (τ.injective ?_)⟩
  change τ (algebraMap K M (i^2)) = τ (algebraMap K M (-1))
  rw [map_pow,map_pow,hi,Complex.I_sq,map_neg,map_one,map_neg,map_one]

theorem many_base_imaginary_orbit (τ : M →ₐ[ℚ] ℂ) (h : ∃ i : K, i^2 = -1) :
    ∃ i : K, τ (algebraMap K M i) = Complex.I ∧
      ∀ g : M ≃ₐ[K] M, τ (g (algebraMap K M i)) = Complex.I := by
  obtain ⟨i,hi⟩ := many_base_imaginary τ h
  exact ⟨i,hi,fun g => by rw [g.commutes,hi]⟩

end Q484.JointCrystal
