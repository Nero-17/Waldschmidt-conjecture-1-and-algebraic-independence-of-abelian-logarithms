import Q484.HeightFull.ChosenSignedLiftedMass
namespace Q484.JointCrystal
open Q484.Signed.Direct Q484.HeightGrid Q484.Smooth Q484.Tensor MvPolynomial
open scoped Classical
variable {F X Y I J S Z W : Type} [Field F] [CharZero F] [Fintype X] [DecidableEq X]
  [Fintype I] [Fintype J] [Fintype S]

set_option maxHeartbeats 1500000 in
theorem signed_lifted_bits (σ : F →ₐ[ℚ] ℂ) (k : ℕ)
    (P : Z → Matrix X X (MvPolynomial (FinalParam I J S) F))
    (right lift : Z → Matrix X X F) (words : W → List Z)
    (out : Matrix Y X F) (input : Matrix X Y F)
    (A B L : Z → ℝ) (ha : ∀ z, 0 ≤ A z) (hb : ∀ z, 0 ≤ B z) (hl : ∀ z, 0 ≤ L z)
    (hp : ∀ z i, ∑ j, nodeMass σ 1 (rename signedSlot (P z i j)) ≤ A z)
    (hr : ∀ z i, ∑ j, ‖σ (right z i j)‖ ≤ B z)
    (hc : ∀ z i, ∑ j, ‖σ (lift z i j)‖ ≤ L z)
    {a b c o d H : ℝ} {n : ℕ}
    (hA : ∀ z, A z ≤ (2:ℝ)^a) (hB : ∀ z, B z ≤ (2:ℝ)^b) (hL : ∀ z, L z ≤ (2:ℝ)^c)
    (hlen : ∀ w, (words w).length ≤ n)
    (ho : ∀ y, ∑ i, ‖σ (out y i)‖ ≤ (2:ℝ)^o) (hi : ∀ i j, ‖σ (input i j)‖ ≤ (2:ℝ)^d)
    (hcost : 1 + o + ((n:ℝ) * max 0 (1 + max (a+b) c) + d) ≤ H)
    (l : W × Y) (j : Y) :
    let ops := fun z => (P z * (right z).map (C : F →+* MvPolynomial (FinalParam I J S) F) +
      (lift z).map (C : F →+* MvPolynomial (FinalParam I J S) F)).map (rename signedSlot)
    nodeMass σ 1 (sliceMatrix ops words
      (manyScalarPolynomial F S (SignedSlot I J S) k Sum.inr • out.map C) (input.map C) l j) ≤
      (2:ℝ)^H := by
  intro ops
  have h₂ : (0:ℝ) < 2 := by norm_num
  have h₁ : (1:ℝ) ≤ 2 := by norm_num
  have letter (z : Z) : A z * B z + L z ≤ (2:ℝ)^(max 0 (1 + max (a+b) c)) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h₁ (le_max_right _ _))
    rw [Real.rpow_add h₂, Real.rpow_one, two_mul]
    refine add_le_add ?_ ((hL z).trans (Real.rpow_le_rpow_of_exponent_le h₁ (le_max_right _ _)))
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h₁ (le_max_left _ _))
    rw [Real.rpow_add h₂]
    exact mul_le_mul (hA z) (hB z) (hb z) (by positivity)
  have product (w : List Z) :
      (w.map fun z => A z * B z + L z).prod ≤ (2:ℝ)^((w.length:ℝ)*max 0 (1+max (a+b) c)) := by
    induction w with
    | nil => simp
    | cons z w ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_mul (w.length : ℝ) 1, one_mul, Real.rpow_add h₂, mul_comm (A z * B z + L z)]
      refine mul_le_mul ih (letter z) (add_nonneg (mul_nonneg (ha z) (hb z)) (hl z)) (by positivity)
  have prodBound := (product (words l.1)).trans (Real.rpow_le_rpow_of_exponent_le h₁
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hlen l.1)) (le_max_left (0:ℝ) (1+max (a+b) c))))
  refine (signed_lifted_mass σ k P right lift words out input A B L ha hb hl hp hr hc l j
    (by positivity : 0 ≤ (2:ℝ)^d) (fun i => hi i j)).trans ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h₁ hcost)
  rw [Real.rpow_add h₂, Real.rpow_add h₂ 1 o, Real.rpow_one, Real.rpow_add h₂]
  have pn : 0 ≤ ((words l.1).map fun z => A z * B z + L z).prod := by
    apply List.prod_nonneg
    intro u h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact add_nonneg (mul_nonneg (ha z) (hb z)) (hl z)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (ho l.2) (by norm_num))
    (mul_le_mul_of_nonneg_right prodBound (by positivity)) (by positivity) (by positivity)

#print axioms signed_lifted_bits
end Q484.JointCrystal
