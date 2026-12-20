import Mathlib
namespace Q484.Arch
theorem pairChartProdN7 {ι : Type} (s : Finset ι)
    (x y : ι → ℂ) (b : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, ‖x i‖ ≤ b i) (hy : ∀ i, ‖y i‖ ≤ b i)
    (hd : ∀ i, ‖x i - y i‖ ≤ ε * b i) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤
      s.card * ε * ∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have py : ‖∏ j ∈ s, y j‖ ≤ ∏ j ∈ s, b j := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ => hy j)
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.prod_insert hi,
      Finset.card_insert_of_notMem hi,
      show ∀ a b c d : ℂ, a*b-c*d = a*(b-d)+(a-c)*d from by intros; ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_mul]
    refine (add_le_add (mul_le_mul (hx i) ih (norm_nonneg _) (hb i))
      (mul_le_mul (hd i) py (norm_nonneg _) (mul_nonneg hε (hb i)))).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem pairChartTotalN7 {ι : Type} (s : Finset ι)
    (x y : ι → ℂ) (b : ι → ℝ) (t : ι → ℕ) (J : ℕ)
    {ε r : ℝ} (hε : 0 ≤ ε) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : ∑ i ∈ s, t i ≤ J) (hb : ∀ i, 0 ≤ b i)
    (hx : ∀ i, ‖x i‖ ≤ b i / r ^ t i) (hy : ∀ i, ‖y i‖ ≤ b i / r ^ t i)
    (hd : ∀ i, ‖x i - y i‖ ≤ ε * (b i / r ^ t i)) :
    ‖(∏ i ∈ s, x i) - ∏ i ∈ s, y i‖ ≤
      s.card * ε * ((∏ i ∈ s, b i) / r ^ J) := by
  refine (pairChartProdN7 s x y (fun i => b i / r ^ t i) hε
    (fun i => div_nonneg (hb i) (by positivity)) hx hy hd).trans ?_
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (Finset.prod_nonneg fun i _ => hb i) (by positivity)
    (pow_le_pow_of_le_one hr.le hr' ht)) (by positivity)
#print axioms pairChartTotalN7
end Q484.Arch
