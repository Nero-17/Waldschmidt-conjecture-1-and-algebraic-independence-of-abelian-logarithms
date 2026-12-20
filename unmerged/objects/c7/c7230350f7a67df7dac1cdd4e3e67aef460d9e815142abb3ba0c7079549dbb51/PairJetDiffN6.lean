import Q484.JointCrystal.PairPowerDiffN6
namespace Q484.MovingCompare
theorem pairJetDiffN6 {ι : Type} (s : Finset ι) (a : ι → ℕ)
    (x y : ι → ℂ) {M δ : ℝ} (hM : 1 ≤ M) (hx : ∀ i, ‖x i‖ ≤ M)
    (hy : ∀ i, ‖y i‖ ≤ M) (hd : ∀ i, ‖x i - y i‖ ≤ δ) (hδ : 0 ≤ δ) :
    ‖(∏ i ∈ s, x i ^ a i / ((a i).factorial : ℂ)) -
      (∏ i ∈ s, y i ^ a i / ((a i).factorial : ℂ))‖ ≤
      ((∑ i ∈ s, a i : ℕ) : ℝ) * M ^ (∑ i ∈ s, a i) * δ := by
  classical
  have hm : 0 ≤ M := le_trans zero_le_one hM
  have one (z : ℂ) (hz : ‖z‖ ≤ M) (n : ℕ) :
      ‖z ^ n / (n.factorial : ℂ)‖ ≤ M ^ n := by
    rw [norm_div,norm_pow,Complex.norm_natCast]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos n)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hz _)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have py : ‖∏ j ∈ s, y j ^ a j / ((a j).factorial : ℂ)‖ ≤ M ^ (∑ j ∈ s, a j) := by
      rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => one _ (hy j) _)
    rw [show ∀ a b c d : ℂ, a*b-c*d = a*(b-d)+(a-c)*d from by intros; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    refine (add_le_add (mul_le_mul (one _ (hx i) _) ih (norm_nonneg _) (by positivity))
      (mul_le_mul (pairPowerDiffN6 (a i) hM (hx i) (hy i) (hd i)) py
        (norm_nonneg _) (by positivity))).trans ?_
    rw [pow_add,Nat.cast_add]
    exact le_of_eq (by ring)
#print axioms pairJetDiffN6
end Q484.MovingCompare

