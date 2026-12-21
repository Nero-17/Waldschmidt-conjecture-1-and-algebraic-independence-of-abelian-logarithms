import JActualTower1535Grid
namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

private theorem tower1549Log (X : Type) [Fintype X] (n : ℕ)
    (W : ℝ) (hW : 1 ≤ W) :
    Real.logb 2 (max 1 ((Fintype.card X : ℝ) ^ (n + 1) * W ^ 2 * W ^ n)) ≤
      ((n : ℝ) + 1) * Real.logb 2 (max 1 (Fintype.card X : ℝ)) +
      ((n : ℝ) + 2) * Real.logb 2 W := by
  have hc : 1 ≤ max 1 (Fintype.card X : ℝ) := le_max_left _ _
  have hw : 0 < W := zero_lt_one.trans_le hW
  have hp : 0 < max 1 (Fintype.card X : ℝ) := zero_lt_one.trans_le hc
  have hbound :
      max 1 ((Fintype.card X : ℝ) ^ (n + 1) * W ^ 2 * W ^ n) ≤
        (max 1 (Fintype.card X : ℝ)) ^ (n + 1) * W ^ (n + 2) := by
    apply max_le
    · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (one_le_pow₀ hW)
    · rw [mul_assoc, mul_comm (W ^ 2), ← pow_add]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _) (pow_nonneg hw.le _)
  refine (Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
    (zero_lt_one.trans_le (le_max_left _ _)) hbound).trans_eq ?_
  unfold Real.logb
  rw [Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hw.ne'), Real.log_pow, Real.log_pow]
  push_cast
  ring

theorem tower1549Budget {F X J V L : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n size : ℕ}
    (places : Finset L) (shift : L → Fin n × Bool → Matrix X X (MvPolynomial V F))
    (grid : L → V → Fin size → ℤ) (out : Matrix J X F) (input : Matrix X J F)
    (budget : ℝ)
    (D : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (hz : ∀ v ∈ places, ∀ z k, ‖(grid v z k : ℂ)‖ ≤ R)
    (degree : ∀ v ∈ places, ∀ t a b, (shift v t a b).totalDegree ≤ D)
    (bounds : ∀ v ∈ places, ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 1 ≤ W ∧
      (∀ t a b, let p := shift v t a b
        ∃ A : ℝ, 0 ≤ A ∧ (∀ j ∈ p.support, IdealClears G (p.coeff j)) ∧
          (∀ (σ : F →ₐ[ℚ] ℂ) j, j ∈ p.support → ‖σ (p.coeff j)‖ ≤ A) ∧
          (p.support.card : ℝ) * (A * R ^ D) ≤ W) ∧
      (∀ a b, IdealClears G (out a b) ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (out a b)‖ ≤ W) ∧
      (∀ a b, IdealClears G (input a b) ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (input a b)‖ ≤ W) ∧
      normalizedLogNorm (G^(n+2)) / Real.log 2 +
        (((n : ℝ) + 1) * Real.logb 2 (max 1 (Fintype.card X : ℝ)) +
          ((n : ℝ) + 2) * Real.logb 2 W) ≤ budget) :
    ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun t => (shift v t).map
        (MvPolynomial.eval (fun z => (grid v z (i z) : F)))) out input budget := by
  apply tower1535Grid places shift grid out input budget D R hR hz degree
  intro v hv
  obtain ⟨G,W,hG,hW,hp,ho,hi,cost⟩ := bounds v hv
  exact ⟨G,W,hG,zero_le_one.trans hW,hp,ho,hi,
    (add_le_add le_rfl (tower1549Log X n W hW)).trans cost⟩

#print axioms tower1549Budget
end Q484.OnePlaceFull
