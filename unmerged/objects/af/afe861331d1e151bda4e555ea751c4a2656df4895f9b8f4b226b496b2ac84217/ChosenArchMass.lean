import Q484.HeightFull.ChosenNear
import Q484.HeightFull.ChosenArchBits

namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
noncomputable section
variable {F V I J X Y : Type} [Field F] [CharZero F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]

theorem nodeMass_base (σ : F →ₐ[ℚ] ℂ) (P : MvPolynomial V ℚ) :
    nodeMass σ 1 (MvPolynomial.map (algebraMap ℚ F) P) =
      nodeMass (Algebra.ofId ℚ ℂ) 1 P := by
  simp only [nodeMass, support_map_of_injective _ (algebraMap ℚ F).injective,
    coeff_map,AlgHom.commutes]
  rfl

theorem receive_arch_mass (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (L b : ℕ) (H C : ℝ)
    (hmass : ∀ v ∈ s, ∀ (σ : F →ₐ[ℚ] ℂ) i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2:ℝ)^H)
    (hL : 1 ≤ L)
    (hc : ∀ w, nodeMass (Algebra.ofId ℚ ℂ) 1 (coefficients row col r f a ℚ w) ≤ (2:ℝ)^C) :
    archBudget row col r f a s P L b ≤
      (2:ℝ)^((H + (b:ℝ)*Real.logb 2 L) + (C + (fixedDegree row col r f a:ℝ)*Real.logb 2 L)) := by
  unfold archBudget
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  refine mul_le_mul (chosenNearJetBits r s P L b H hmass hL) ?_
    (mul_nonneg (globalMass_nonneg _ _) (by positivity)) (by positivity)
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_comm (fixedDegree row col r f a:ℝ),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by exact_mod_cast (show 0 < L by omega)),
    Real.rpow_natCast]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold globalMass
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · positivity
  obtain ⟨⟨σ,w⟩,_,rfl⟩ := Finset.mem_image.mp hy
  have hx := hc w
  simp only [coefficients,nodeMass_base σ] 
  simpa only [coefficients,nodeMass_base (Algebra.ofId ℚ ℂ)] using hx

#print axioms receive_arch_mass
end
end Q484.HeightGrid
