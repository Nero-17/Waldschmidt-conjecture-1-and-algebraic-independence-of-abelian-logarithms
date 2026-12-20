import Q484.CrystalFull.JetModelSharedParameter
namespace Q484.CrystalFull
open Q484.Crystal
theorem manyPairUniformParameter {I F K : Type*} [Finite I] [Field F] [CharZero F] [NormedField K]
    (φ : F →+* K) (E₀ : WeierstrassCurve F) (E : I → WeierstrassCurve F)
    (close : ∀ i k, ‖φ (jetModelCoeffs (E i) k) - φ (jetModelCoeffs E₀ k)‖ < 1)
    {ℓ : ℕ} (hp : ℓ.Prime) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ)) :
    ∃ u : F, u ≠ 0 ∧
      ((∃ i k, u = jetModelCoeffs (E i) k - jetModelCoeffs E₀ k) ∨
       (u = (ℓ:F) ∧ ∀ i k, jetModelCoeffs (E i) k = jetModelCoeffs E₀ k)) ∧
    ∃ ρ : ℝ, ρ < 1 ∧
      ∀ {D : Type} [NormedField D] (ψ : F →+* D), (∀ x, ‖ψ x‖ = ‖φ x‖) →
      ‖ψ u‖ < ρ ∧ ∀ i k, ‖ψ (jetModelCoeffs (E i) k) - ψ (jetModelCoeffs E₀ k)‖ ≤ ‖ψ u‖ := by
  have small : ‖φ (ℓ:F)‖ < 1 := by
    rw [map_natCast,hπ]
    exact div_lt_self one_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨u,hu,hs,hd,choice⟩ := jetModelSharedParameter_aux φ E₀ E close
    (ℓ:F) (Nat.cast_ne_zero.mpr hp.ne_zero) small
  obtain ⟨ρ,hr,hr'⟩ := exists_between hs
  refine ⟨u,hu,choice,ρ,hr',?_⟩
  intro D _ ψ agree
  rw [agree u]
  refine ⟨hr,?_⟩
  intro i k
  rw [← map_sub,agree,map_sub]
  exact hd i k
#print axioms manyPairUniformParameter
end Q484.CrystalFull
