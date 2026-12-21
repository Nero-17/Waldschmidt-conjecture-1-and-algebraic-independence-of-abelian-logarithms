import JActualFine20LatticeBasis
import JActualFine20LatticeCover
import Q484.Height.Lattice
namespace Q484.Height
open Matrix
variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]
    {M : Type} [AddCommGroup M] [Module ℤ_[p] M]

theorem fine20ProjectionInj (π : M →ₗ[ℤ_[p]] (I → ℤ_[p]))
    (j : M → Option I → ℚ_[p]) (hj : Function.Injective j)
    (q : Option I → ℚ_[p]) (hq : q none ≠ 0)
    (hf : ∀ x, ∑ i, q i * j x i = 0)
    (hπ : ∀ x i, algebraMap ℤ_[p] ℚ_[p] (π x i) = j x (some i)) :
    Function.Injective π := by
  intro x y hxy
  have he (i : I) : j x (some i) = j y (some i) := by
    rw [← hπ, ← hπ, hxy]
  apply hj
  funext i
  cases i with
  | some i => exact he i
  | none =>
    have hx := hf x
    have hy := hf y
    rw [Fintype.sum_option] at hx hy
    simp only [he] at hx
    exact mul_left_cancel₀ hq (add_right_cancel (hx.trans hy.symm))

theorem fine20ProjectedGram {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L]
    (π : M →ₗ[ℤ_[p]] (I → ℤ_[p])) (inj : Function.Injective π)
    (axes : ∀ i : I, ∃ a : ℕ, (p : ℤ_[p]) ^ a • Pi.single i 1 ∈ π.range)
    (b : Module.Basis I ℤ_[p] π.range) (G : Matrix I I L)
    (ht : Transcendental K G.det) :
    ∃ (e : Module.Basis I ℤ_[p] M) (J : Matrix I I ℤ),
      (∀ i j, π (e j) i = (J i j : ℤ_[p])) ∧ J.det ≠ 0 ∧
      Transcendental K (((Int.castRingHom L).mapMatrix J)ᵀ * G *
        (Int.castRingHom L).mapMatrix J).det := by
  obtain ⟨a,cover⟩ := fine20UniformCover π.range (p : ℤ_[p]) axes
  obtain ⟨e,J,hJ⟩ := fine20LiftIntegerBasis π inj a cover b
  have hne := fine20IntegerDetNe π a cover e J hJ
  exact ⟨e,J,hJ,hne,integer_gram_det_transcendental G ht J hne⟩
end Q484.Height
