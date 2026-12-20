import Q484.HeightGrid.ArchMass
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial
variable {F V I J X Y : Type} [Field F] [CharZero F]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]
  (r : ℕ) (s : Finset V)
  (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
  (L b : ℕ) (H : ℝ)
  (hmass : ∀ v ∈ s, ∀ (σ : F →ₐ[ℚ] ℂ) i j, ∑ w, nodeMass σ 1 (P v i j w) ≤ (2:ℝ)^H)
include hmass
theorem chosenNearJet : jetBudget r s P L b ≤ (2:ℝ)^H * (L:ℝ)^b := by
  unfold jetBudget globalMass
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · positivity
  obtain ⟨⟨v,σ,i,j⟩,hv,rfl⟩ := Finset.mem_image.mp hy
  exact hmass v (Finset.mem_product.mp hv).1 σ i j

theorem chosenNearJetBits (hL : 1 ≤ L) :
    jetBudget r s P L b ≤ (2:ℝ)^(H + (b:ℝ)*Real.logb 2 L) := by
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),mul_comm (b:ℝ),Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by exact_mod_cast (show 0 < L by omega)),
    Real.rpow_natCast] 
  exact chosenNearJet r s P L b H hmass

#print axioms chosenNearJetBits
end Q484.HeightGrid
