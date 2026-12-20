import Q484.HeightComplex.GridNodeMass

namespace Q484.Signed.Direct
variable {F Y J Z Λ : Type} [Field F] [CharZero F] [Fintype J]

theorem finalJetPsiScalar_unit (σ : F →ₐ[ℚ] ℂ)
    {N : ℕ} (a : Y → ℕ) (ha : ∀ y, a y < N) (y : Y) :
    ‖σ ((a y : F) / (N : F))‖ ≤ 1 := by
  rw [map_div₀, map_natCast, map_natCast, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  have h : (a y : ℝ) < N := by exact_mod_cast ha y
  exact (div_le_one (lt_of_le_of_lt (Nat.cast_nonneg _) h)).mpr h.le

theorem finalJetPsiTorus_unit (σ : F →ₐ[ℚ] ℂ)
    (tor : Y → J → Fˣ) {ord : ℕ} (ho : ord ≠ 0)
    (ht : ∀ y j, (tor y j : F)^ord = 1) (expo : J → ℤ) (y : Y) :
    ‖σ (∏ j, (tor y j : F)^expo j)‖ = 1 := by
  have hu (j : J) : ‖σ (tor y j : F)‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one ho).mp
    rw [← norm_pow, ← map_pow, ht, map_one, norm_one, one_pow]
  rw [map_prod, norm_prod]
  exact Finset.prod_eq_one fun j _ => by rw [map_zpow₀, norm_zpow, hu, one_zpow]

theorem finalJetManyPsi_unit (σ : F →ₐ[ℚ] ℂ) (x₀ : Y → F)
    {N : ℕ} (a : Y → ℕ) (ha : ∀ y, a y < N) (hx : ∀ y, x₀ y = (a y : F) / (N : F))
    (tor : Y → J → Fˣ) {ord : ℕ} (ho : ord ≠ 0) (ht : ∀ y j, (tor y j : F)^ord = 1)
    (s : Z → Finset Λ) (expo : Z → Λ → J → ℤ) :
    (∀ y, ‖σ (x₀ y)‖ ≤ 1) ∧
    (∀ u l, l ∈ s u → ∀ y, ‖σ (∏ j, (tor y j : F)^expo u l j)‖ ≤ 1) := by
  constructor
  · intro y
    rw [hx]
    exact finalJetPsiScalar_unit σ a ha y
  · exact fun u l _ y => (finalJetPsiTorus_unit σ tor ho ht (expo u l) y).le

#print axioms finalJetManyPsi_unit
end Q484.Signed.Direct
