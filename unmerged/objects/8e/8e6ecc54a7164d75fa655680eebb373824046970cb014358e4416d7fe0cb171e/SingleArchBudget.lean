import Q484.HeightGrid.ArchMass

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix

private theorem globalMass_two {T : Type} (s : Finset T) (m : T → ℝ)
    {p : ℝ} (h : ∀ t ∈ s, m t ≤ (2 : ℝ)^p) :
    globalMass s m ≤ (2 : ℝ)^p := by
  unfold globalMass
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · positivity
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
  exact h t ht

private theorem mass_times_power {M p ℓ : ℝ} {L : ℕ} (hM : M ≤ (2 : ℝ)^p)
    (hL : (L : ℝ) ≤ (2 : ℝ)^ℓ) (b : ℕ) :
    M * (L : ℝ)^b ≤ (2 : ℝ)^(p + ℓ*b) := by
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast]
  exact mul_le_mul hM (pow_le_pow_left₀ (Nat.cast_nonneg _) hL b) (by positivity) (by positivity)

variable {F V I J X Y : Type} [Field F] [CharZero F]
  [Finite I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]

omit [Finite I] in
theorem singleArchBudget (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (L b : ℕ) {p c ℓ J₀ A : ℝ}
    (hP : ∀ v ∈ s, ∀ σ i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2 : ℝ)^p)
    (hC : ∀ σ w, nodeMass σ 1 (coefficients row col r f a F w) ≤ (2 : ℝ)^c)
    (hL : (L : ℝ) ≤ (2 : ℝ)^ℓ) (hJ : p + ℓ*b ≤ J₀)
    (hA : 1 + max 0 (J₀ + (c + ℓ * fixedDegree row col r f a)) ≤ A) :
    archBudget row col r f a s P L b + 1 ≤ (2 : ℝ)^A ∧
      jetBudget r s P L b ≤ (2 : ℝ)^J₀ := by
  have hj : jetBudget r s P L b ≤ (2 : ℝ)^J₀ := by
    unfold jetBudget
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hJ)
    refine mass_times_power (globalMass_two _ _ ?_) hL b
    intro t ht
    exact hP t.1 (Finset.mem_product.mp ht).1 t.2.1 t.2.2.1 t.2.2.2
  refine ⟨?_, hj⟩
  have ha : archBudget row col r f a s P L b ≤
      (2 : ℝ)^(J₀ + (c + ℓ * fixedDegree row col r f a)) := by
    rw [archBudget, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    refine mul_le_mul hj (mass_times_power (globalMass_two _ _ ?_) hL _)
      (mul_nonneg (globalMass_nonneg _ _) (by positivity)) (by positivity)
    intro t _
    exact hC t.1 t.2
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hA)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, two_mul]
  exact add_le_add (ha.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_right _ _)))
    (Real.one_le_rpow (by norm_num) (le_max_left _ _))

#print axioms singleArchBudget

theorem singleFrameBudget (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (L b : ℕ) {J₀ q c ℓ j : ℝ}
    (hjet : jetBudget r s P L b ≤ (2 : ℝ)^J₀)
    (hframe : ∀ x y, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) 1 ((shearPoly row col).adjugate x k) *
      ‖(samplePeriodMatrix I J U)⁻¹ k y‖ ≤ (2 : ℝ)^q)
    (hcard : (Fintype.card (Col I J) : ℝ) ≤ (2 : ℝ)^c)
    (hL : (L : ℝ) ≤ (2 : ℝ)^ℓ)
    (hJ : J₀ + (c + (q + ℓ * frameDegree row col)) * ((2*r : ℕ) : ℝ) ≤ j) :
    jetBudget r s P L b * ((Fintype.card (Col I J) : ℝ)^(2*r) *
      (frameBudget row col U L)^(2*r)) ≤ (2 : ℝ)^j := by
  have hf : frameBudget row col U L ≤ (2 : ℝ)^(q + ℓ * frameDegree row col) := by
    unfold frameBudget
    refine mass_times_power (globalMass_two _ _ ?_) hL _
    intro t _
    exact hframe t.1 t.2
  have hn := frameBudget_nonneg row col U L
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hJ)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_natCast, Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← mul_pow]
  exact mul_le_mul hjet (pow_le_pow_left₀ (by positivity)
    (mul_le_mul hcard hf hn (by positivity)) _) (by positivity) (by positivity)

omit [Finite I] [DecidableEq (Col I J)] in
theorem singleWordMass (r : ℕ) (σ : F →ₐ[ℚ] ℂ)
    (P : Word I J r → MvPolynomial (MarkParam I J) F)
    {u v z p : ℝ}
    (hw : (Fintype.card (Word I J r) : ℝ) ≤ (2 : ℝ)^u)
    (hs : ∀ w, ((P w).support.card : ℝ) ≤ (2 : ℝ)^v)
    (hc : ∀ w e, e ∈ (P w).support → ‖σ ((P w).coeff e)‖ ≤ (2 : ℝ)^z)
    (hp : u + (v + z) ≤ p) :
    ∑ w, nodeMass σ 1 (P w) ≤ (2 : ℝ)^p := by
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp)
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (Finset.sum_le_sum (s := Finset.univ)
    (g := fun _ => (2 : ℝ)^v * (2 : ℝ)^z) ?_) ?_
  · intro w _
    have h := nodeMass_le σ 1 le_rfl (P w) (le_refl _) (hc w)
    simp only [Nat.cast_one, one_pow, mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hs w) (by positivity))
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hw (by positivity)

#print axioms singleFrameBudget
#print axioms singleWordMass
end Q484.HeightGrid
