import Q484.HeightFull.ChosenSignedFixedRows

namespace Q484.SingleCrystal
open Q484.HeightGrid Q484.Signed.Direct

theorem streamWordMass {F V X Ξ : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
    (P : Ξ → Matrix X X (MvPolynomial V F)) {B : ℝ}
    (hP : ∀ (τ : F →ₐ[ℚ] ℂ) z i, ∑ j, nodeMass τ 1 (P z i j) ≤ B)
    (L : List Ξ) {k : ℕ} (hk : L.length ≤ k) :
    ∀ (τ : F →ₐ[ℚ] ℂ) i, ∑ j, nodeMass τ 1 ((L.map P).prod i j) ≤ (max 1 B)^k := by
  intro τ i
  refine le_trans ?_ (pow_le_pow_right₀ (le_max_left 1 B) hk)
  clear hk
  induction L generalizing i with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero, Finset.sum_eq_single i]
    · simp [nodeMass]
    · intro j _ h
      simp [Matrix.one_apply, Ne.symm h, nodeMass]
    · simp
  | cons z L ih =>
    rw [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact signed_row_mul τ (P z) (L.map P).prod i
      (pow_nonneg (le_trans zero_le_one (le_max_left 1 B)) _)
      ((hP τ z i).trans (le_max_right 1 B)) ih

#print axioms streamWordMass
end Q484.SingleCrystal
