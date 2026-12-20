import Q484.HeightFull.ChosenSignedCorrectedMass

namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.HeightGrid Q484.Smooth Q484.Tensor MvPolynomial
open scoped Classical
variable {F X Y I J S Z W : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
  [Fintype I] [Fintype J] [Fintype S]

theorem signed_scalar_mass (σ : F →ₐ[ℚ] ℂ) (k : ℕ) :
    nodeMass σ 1 (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr) ≤ 2 := by
  rw [gridNodeSimplex, manyScalarPolynomial, map_sub, map_one, map_mul, map_pow,
    MvPolynomial.map_X, MvPolynomial.map_X]
  refine (simplexMass_sub _ _).trans ?_
  rw [show (2 : ℝ) = 1 + 1 by norm_num]
  refine add_le_add simplexMass_one ((simplexMass_mul _ _).trans ?_)
  exact mul_le_one₀ (simplexMass_X _) (simplexMass_nonneg _)
    ((simplexMass_pow _ _).trans (pow_le_one₀ (simplexMass_nonneg _) (simplexMass_X _)))

set_option maxHeartbeats 1500000 in
theorem signed_lifted_mass (σ : F →ₐ[ℚ] ℂ) (k : ℕ)
    (P : Z → Matrix X X (MvPolynomial (FinalParam I J S) F))
    (right lift : Z → Matrix X X F) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F)
    (A B L : Z → ℝ) (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, 0 ≤ B z) (hl : ∀ z, 0 ≤ L z)
    (hp : ∀ z i, ∑ j, nodeMass σ 1 (rename signedSlot (P z i j)) ≤ A z)
    (hr : ∀ z i, ∑ j, ‖σ (right z i j)‖ ≤ B z)
    (hc : ∀ z i, ∑ j, ‖σ (lift z i j)‖ ≤ L z)
    (l : W × Y) (j : Y) {D : ℝ} (hd : 0 ≤ D) (hi : ∀ i, ‖σ (input i j)‖ ≤ D) :
    let ops := fun z => (P z * (right z).map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift z).map (C : F →+* MvPolynomial (FinalParam I J S) F)).map (rename signedSlot)
    nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr • out.map C) (input.map C) l j) ≤
      2 * (∑ i, ‖σ (out l.2 i)‖) * (((words l.1).map fun z => A z * B z + L z).prod * D) := by
  intro ops
  have hn (z : Z) := add_nonneg (mul_nonneg (ha z) (hb z)) (hl z)
  have hw := gridNodeWord σ ops (input.map C) (words l.1) j hd
    (fun i => (gridNodeConst σ _).trans (hi i)) _ hn
    (fun z i => signed_corrected_row σ (P z) (right z) (lift z) i (hb z) (hp z i) (hr z) (hc z i))
  have hprod : 0 ≤ ((words l.1).map fun z => A z * B z + L z).prod := by
    apply List.prod_nonneg
    intro a h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact hn z
  refine (gridNodeMatrix σ (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr • out.map C)
    _ l.2 j hw).trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hprod hd))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (gridNodeMul σ _ _).trans (mul_le_mul (signed_scalar_mass σ k) (gridNodeConst σ _)
    (nodeMass_pos₀ _ _ _) (by norm_num))

#print axioms signed_scalar_mass
#print axioms signed_lifted_mass
end Q484.JointCrystal
