import JActualTower1512Nodes
namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

theorem tower1535Grid {F X J V L : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n size : ℕ}
    (places : Finset L) (shift : L → Fin n × Bool → Matrix X X (MvPolynomial V F))
    (grid : L → V → Fin size → ℤ) (out : Matrix J X F) (input : Matrix X J F)
    (budget : ℝ)
    (D : ℕ) (R : ℝ) (hR : 1 ≤ R)
    (hz : ∀ v ∈ places, ∀ z k, ‖(grid v z k : ℂ)‖ ≤ R)
    (degree : ∀ v ∈ places, ∀ t a b, (shift v t a b).totalDegree ≤ D)
    (bounds : ∀ v ∈ places, ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 0 ≤ W ∧
      (∀ t a b, let p := shift v t a b
        ∃ A : ℝ, 0 ≤ A ∧ (∀ j ∈ p.support, IdealClears G (p.coeff j)) ∧
          (∀ (σ : F →ₐ[ℚ] ℂ) j, j ∈ p.support → ‖σ (p.coeff j)‖ ≤ A) ∧
          (p.support.card : ℝ) * (A * R ^ D) ≤ W) ∧
      (∀ a b, IdealClears G (out a b) ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (out a b)‖ ≤ W) ∧
      (∀ a b, IdealClears G (input a b) ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (input a b)‖ ≤ W) ∧
      normalizedLogNorm (G^(n+2)) / Real.log 2 +
        Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n)) ≤ budget) :
    ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun t => (shift v t).map
        (MvPolynomial.eval (fun z => (grid v z (i z) : F)))) out input budget := by
  apply tower1512Nodes places shift grid out input budget
  intro v hv i
  obtain ⟨G,W,hG,hW,hp,ho,hi,cost⟩ := bounds v hv
  refine ⟨G,W,hG,hW,?_,ho,hi,cost⟩
  intro t a b
  obtain ⟨A,hA,clear,height,hcost⟩ := hp t a b
  refine ⟨A,R ^ D,hA,clear,height,?_,hcost⟩
  intro j hj
  have hd : (∑ z ∈ j.support, j z) ≤ D :=
    (MvPolynomial.le_totalDegree hj).trans (degree v hv t a b)
  rw [Int.cast_prod, norm_prod]
  refine le_trans ?_ (pow_le_pow_right₀ hR hd)
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun z _ => ?_
  rw [Int.cast_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz v hv z (i z)) _

#print axioms tower1535Grid
end Q484.OnePlaceFull
