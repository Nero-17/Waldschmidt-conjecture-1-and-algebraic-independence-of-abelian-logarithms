import Q484.JointCrystal.Entry75BettiPairing

namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull Module
open scoped TensorProduct
set_option maxHeartbeats 1800000

variable {F H : Type*} [Field F] [CharZero F] [Algebra F ℂ]
    [AddCommGroup H] [Module ℚ H]
    (E : WeierstrassCurve F) [E.IsElliptic] (a : Basis (Fin 2) F (transportH1 E))
    (b : Basis (Fin 2) ℚ H)
    (G : Module.End F (transportH1 E)) (u : Module.End ℚ H)
    (pair : (ℂ ⊗[F] transportH1 E) →ₗ[ℂ] (ℂ ⊗[ℚ] H) →ₗ[ℂ] ℂ)

noncomputable def entry75PeriodMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => pair (1 ⊗ₜ[F] a i) (1 ⊗ₜ[ℚ] b j)

theorem entry75PeriodBasis
    (regular : (entry75PeriodMatrix E a b pair).det ≠ 0)
    (compatible : ∀ i j, pair (1 ⊗ₜ[F] G (a i)) (1 ⊗ₜ[ℚ] b j) =
      pair (1 ⊗ₜ[F] a i) (1 ⊗ₜ[ℚ] u (b j))) :
    (∀ z, (∀ y, pair z y = 0) → z = 0) ∧
    (∀ v c, pair (1 ⊗ₜ[F] G v) (1 ⊗ₜ[ℚ] c) = pair (1 ⊗ₜ[F] v) (1 ⊗ₜ[ℚ] u c)) := by
  constructor
  · intro z hz
    let P := entry75PeriodMatrix E a b pair
    let r := (a.baseChange ℂ).repr z
    have row (j : Fin 2) : r 0 * P 0 j + r 1 * P 1 j = 0 := by
      have h := hz (1 ⊗ₜ[ℚ] b j)
      rw [← (a.baseChange ℂ).sum_repr z, Fin.sum_univ_two] at h
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, Basis.baseChange_apply] at h
      exact h
    change P.det ≠ 0 at regular
    rw [Matrix.det_fin_two] at regular
    have hr₀ : r 0 = 0 := by
      apply (mul_eq_zero.mp (show r 0 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) = 0 from
        by linear_combination P 1 1 * row 0 - P 1 0 * row 1)).resolve_right regular
    have hr₁ : r 1 = 0 := by
      apply (mul_eq_zero.mp (show r 1 * (P 0 0 * P 1 1 - P 0 1 * P 1 0) = 0 from
        by linear_combination P 0 0 * row 1 - P 0 1 * row 0)).resolve_right regular
    rw [← (a.baseChange ℂ).sum_repr z, Fin.sum_univ_two]
    change r 0 • _ + r 1 • _ = _
    rw [hr₀,hr₁,zero_smul,zero_smul,add_zero]
  · have cmp : pair.comp (G.baseChange ℂ) =
        (pair.flip.comp (u.baseChange ℂ)).flip := by
      apply (a.baseChange ℂ).ext
      intro i
      apply (b.baseChange ℂ).ext
      intro j
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, Basis.baseChange_apply,
        LinearMap.baseChange_tmul]
      exact compatible i j
    intro v c
    have h := DFunLike.congr_fun (DFunLike.congr_fun cmp (1 ⊗ₜ[F] v)) (1 ⊗ₜ[ℚ] c)
    simpa only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.baseChange_tmul] using h

theorem entry75PeriodBasisComparison
    (regular : (entry75PeriodMatrix E a b pair).det ≠ 0)
    (compatible : ∀ i j, pair (1 ⊗ₜ[F] G (a i)) (1 ⊗ₜ[ℚ] b j) =
      pair (1 ⊗ₜ[F] a i) (1 ⊗ₜ[ℚ] u (b j))) :
    ∃ cmp : (ℂ ⊗[F] transportH1 E) ≃ₗ[ℂ] (H →ₗ[ℚ] ℂ),
      ∀ z, cmp (G.baseChange ℂ z) = (cmp z).comp u := by
  obtain ⟨sep,nat⟩ := entry75PeriodBasis E a b G u pair regular compatible
  exact entry75BettiPairing E b G u pair sep nat

#print axioms entry75PeriodBasis
#print axioms entry75PeriodBasisComparison
end Q484.JointCrystal
