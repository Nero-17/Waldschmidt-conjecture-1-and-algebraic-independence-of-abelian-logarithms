import JActualFine20ProjectedGram
namespace Q484.Height
open Matrix
variable {p : ℕ} [Fact p.Prime] {M I : Type} [AddCommGroup M]
    [Module ℤ_[p] M] [DecidableEq I]

theorem fine20AxisCover (π : M →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (h : ∀ i, ∃ x : M, π x i ≠ 0 ∧ ∀ j, j ≠ i → π x j = 0) :
    ∀ i, ∃ a : ℕ, (p : ℤ_[p]) ^ a • Pi.single i (1 : ℤ_[p]) ∈ π.range := by
  intro i
  obtain ⟨x, hxi, hoff⟩ := h i
  refine ⟨(π x i).valuation, (↑((PadicInt.unitCoeff hxi)⁻¹) : ℤ_[p]) • x, ?_⟩
  rw [map_smul]
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    exact (congrArg (fun z : ℤ_[p] => (↑((PadicInt.unitCoeff hxi)⁻¹) : ℤ_[p]) * z)
      (PadicInt.unitCoeff_spec hxi)).trans (by simp [← mul_assoc])
  · simp [Pi.smul_apply, hoff j hj, Pi.single_eq_of_ne hj]

theorem fine20AxisGram [Fintype I] {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    (π : M →ₗ[ℤ_[p]] (I → ℤ_[p])) (inj : Function.Injective π)
    (h : ∀ i, ∃ x : M, π x i ≠ 0 ∧ ∀ j, j ≠ i → π x j = 0)
    (b : Module.Basis I ℤ_[p] M) (G : Matrix I I L) (ht : Transcendental K G.det) :
    ∃ (e : Module.Basis I ℤ_[p] M) (J : Matrix I I ℤ),
      (∀ i j, π (e j) i = (J i j : ℤ_[p])) ∧ J.det ≠ 0 ∧
      Transcendental K (((Int.castRingHom L).mapMatrix J)ᵀ * G *
        (Int.castRingHom L).mapMatrix J).det :=
  fine20ProjectedGram π inj (fine20AxisCover π h)
    (b.map (LinearEquiv.ofInjective π inj)) G ht
end Q484.Height
