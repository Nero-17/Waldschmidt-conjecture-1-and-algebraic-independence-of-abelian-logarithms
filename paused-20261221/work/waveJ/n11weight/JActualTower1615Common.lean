import JActualTower1549Budget
namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

theorem tower1615Common {F X J V L : Type} [Field F] [NumberField F]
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
    (∃ H : Ideal (𝓞 F), H ≠ ⊥ ∧
      (∀ v ∈ places, ∀ t a b j, j ∈ (shift v t a b).support →
        IdealClears H ((shift v t a b).coeff j)) ∧
      (∀ v ∈ places, ∀ a b, IdealClears H (out a b)) ∧
      (∀ v ∈ places, ∀ a b, IdealClears H (input a b))) ∧
    ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun t => (shift v t).map
        (MvPolynomial.eval (fun z => (grid v z (i z) : F)))) out input budget := by
  refine ⟨?_, tower1549Budget places shift grid out input budget D R hR hz degree bounds⟩
  have localBounds := fun v : ↥places => bounds v v.property
  choose G W h using localBounds
  let H := ∏ v : ↥places, G v
  have sub (v : ↥places) : H ≤ G v := by
    unfold H
    rw [← Finset.mul_prod_erase Finset.univ G (Finset.mem_univ v)]
    exact Ideal.mul_le_left
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · change (∏ v : ↥places, G v) ≠ 0
    exact Finset.prod_ne_zero_iff.mpr fun v _ => (h v).1
  · intro v hv t a b j hj
    obtain ⟨A,_,hc,_⟩ := (h ⟨v,hv⟩).2.2.1 t a b
    exact (hc j hj).restrict (sub ⟨v,hv⟩)
  · intro v hv a b
    exact ((h ⟨v,hv⟩).2.2.2.1 a b).1.restrict (sub ⟨v,hv⟩)
  · intro v hv a b
    exact ((h ⟨v,hv⟩).2.2.2.2.1 a b).1.restrict (sub ⟨v,hv⟩)

#print axioms tower1615Common
end Q484.OnePlaceFull
