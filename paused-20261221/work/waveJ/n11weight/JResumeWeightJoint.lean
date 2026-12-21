import Q484.OnePlaceFull.Joint
namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

theorem resumeWeightJointNodes {F X J V L : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n size : ℕ}
    (places : Finset L) (shift : L → Fin n × Bool → Matrix X X (MvPolynomial V F))
    (grid : L → V → Fin size → ℤ) (out : Matrix J X F) (input : Matrix X J F)
    (budget : ℝ)
    (bounds : ∀ v ∈ places, ∀ i : V → Fin size,
      ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 0 ≤ W ∧
      (∀ y : F, ((∃ t a b, y = MvPolynomial.eval (fun z => (grid v z (i z) : F))
          (shift v t a b)) ∨ (∃ a b, y = out a b) ∨ (∃ a b, y = input a b)) →
        IdealClears G y ∧ ∀ σ : F →ₐ[ℚ] ℂ, ‖σ y‖ ≤ W) ∧
      normalizedLogNorm (G^(n+2)) / Real.log 2 +
        Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n)) ≤ budget) :
    ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun t => (shift v t).map
        (MvPolynomial.eval (fun z => (grid v z (i z) : F)))) out input budget := by
  intro v hv i
  obtain ⟨G, W, hg, hw, h, cost⟩ := bounds v hv i
  have op (t : Fin n × Bool) (a b : X) :=
    h _ (Or.inl ⟨t, a, b, rfl⟩)
  have ho (a : J) (b : X) := h _ (Or.inr (Or.inl ⟨a, b, rfl⟩))
  have hi (a : X) (b : J) := h _ (Or.inr (Or.inr ⟨a, b, rfl⟩))
  exact ⟨G, W, hg, hw, fun t a b => (op t a b).1, fun a b => (ho a b).1,
    fun a b => (hi a b).1, fun σ t a b => (op t a b).2 σ,
    fun σ a b => (ho a b).2 σ, fun σ a b => (hi a b).2 σ, cost⟩

#print axioms resumeWeightJointNodes
end Q484.OnePlaceFull
