import Q484.HeightFull.ChosenArchMass

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

theorem chosenCoefficientBits :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (F : Type) [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) w,
      nodeMass σ 1 (coefficients row col r f a F w) ≤ (2:ℝ)^c := by
  obtain ⟨B,hB⟩ := (Set.finite_range (fun w =>
    nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w))).bddAbove
  refine ⟨max 0 (Real.logb 2 (max 1 B)), le_max_left .., ?_⟩
  intro F instF charF σ w
  have hw : nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w) ≤ B :=
    hB ⟨w,rfl⟩
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (le_max_right 0 (Real.logb 2 (max 1 B))))
  rw [Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num)
    (show 0 < max 1 B from lt_of_lt_of_le zero_lt_one (le_max_left ..))]
  have hmap (P : MvPolynomial (MarkParam I J) ℚ) :
      nodeMass σ 1 (MvPolynomial.map (algebraMap ℚ F) P) =
        nodeMass (Algebra.ofId ℚ ℂ) 1 P := by
    simp only [nodeMass, support_map_of_injective _ (algebraMap ℚ F).injective,
      coeff_map, AlgHom.commutes]
    rfl
  simp only [coefficients, hmap]
  simpa only [coefficients, nodeMass_base (Algebra.ofId ℚ ℂ)] using hw.trans (le_max_right 1 B)

theorem chosenCoefficientEventually {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    ∀ᶠ i in atTop, ∀ (F : Type) [Field F] [CharZero F] (σ : F →ₐ[ℚ] ℂ) w,
      nodeMass σ 1 (coefficients row col r f a F w) ≤ (2:ℝ)^(ρ i) := by
  obtain ⟨c,_,hc⟩ := chosenCoefficientBits row col r f a
  filter_upwards [hρ.eventually (eventually_ge_atTop c)] with i hi
  intro F instF charF σ w
  exact (hc F σ w).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hi)

#print axioms chosenCoefficientBits
#print axioms chosenCoefficientEventually
end Q484.HeightGrid
