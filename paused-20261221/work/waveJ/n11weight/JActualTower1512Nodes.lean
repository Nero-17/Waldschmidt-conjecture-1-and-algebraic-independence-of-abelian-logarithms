import JResumeWeightJoint
import JResumeWeightExpansion
namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

theorem tower1512Nodes {F X J V L : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n size : ℕ}
    (places : Finset L) (shift : L → Fin n × Bool → Matrix X X (MvPolynomial V F))
    (grid : L → V → Fin size → ℤ) (out : Matrix J X F) (input : Matrix X J F)
    (budget : ℝ)
    (bounds : ∀ v ∈ places, ∀ i : V → Fin size,
      ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 0 ≤ W ∧
      (∀ t a b, let p := shift v t a b
        ∃ A R : ℝ, 0 ≤ A ∧ (∀ j ∈ p.support, IdealClears G (p.coeff j)) ∧
          (∀ (σ : F →ₐ[ℚ] ℂ) j, j ∈ p.support → ‖σ (p.coeff j)‖ ≤ A) ∧
          (∀ j ∈ p.support, ‖((∏ z ∈ j.support, grid v z (i z) ^ j z : ℤ) : ℂ)‖ ≤ R) ∧
          (p.support.card : ℝ) * (A * R) ≤ W) ∧
      (∀ a b, IdealClears G (out a b) ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (out a b)‖ ≤ W) ∧
      (∀ a b, IdealClears G (input a b) ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ (input a b)‖ ≤ W) ∧
      normalizedLogNorm (G^(n+2)) / Real.log 2 +
        Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n)) ≤ budget) :
    ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun t => (shift v t).map
        (MvPolynomial.eval (fun z => (grid v z (i z) : F)))) out input budget := by
  apply resumeWeightJointNodes places shift grid out input budget
  intro v hv i
  obtain ⟨G,W,hG,hW,hp,ho,hi,cost⟩ := bounds v hv i
  refine ⟨G,W,hG,hW,?_,cost⟩
  rintro y (⟨t,a,b,rfl⟩ | ⟨a,b,rfl⟩ | ⟨a,b,rfl⟩)
  · let p := shift v t a b
    obtain ⟨A,R,hA,ha,height,gridBound,hcost⟩ := hp t a b
    obtain ⟨clear,arch⟩ := resumeWeightIntegralExpansion G p.support p.coeff
      (fun j => ∏ z ∈ j.support, grid v z (i z) ^ j z) ha A R hA height gridBound
    have he : MvPolynomial.eval (fun z => (grid v z (i z) : F)) p =
        ∑ j ∈ p.support, p.coeff j * ((∏ z ∈ j.support, grid v z (i z) ^ j z : ℤ) : F) := by
      rw [MvPolynomial.eval_eq]
      simp only [Int.cast_prod, Int.cast_pow]
    change IdealClears G (MvPolynomial.eval _ p) ∧ ∀ σ : F →ₐ[ℚ] ℂ,
      ‖σ (MvPolynomial.eval _ p)‖ ≤ W
    rw [he]
    exact ⟨clear,fun σ => (arch σ).trans hcost⟩
  · exact ho a b
  · exact hi a b

#print axioms tower1512Nodes
end Q484.OnePlaceFull
