import JActualTowerNextIdeal
import JResumeWeightJoint
namespace Q484.OnePlaceFull
open Q484.ExtensionsFull Q484.Tensor Q484.Smooth Q484.Criterion
open scoped NumberField Classical

theorem actualTowerNextNodes {F X J V L : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {n size : ℕ}
    (places : Finset L) (shift : L → Fin n × Bool → Matrix X X (MvPolynomial V F))
    (grid : L → V → Fin size → ℤ) (out : Matrix J X F) (input : Matrix X J F)
    (M : ℕ) (hM : M ≠ 0) (budget : ℝ)
    (bounds : ∀ v ∈ places, ∀ i : V → Fin size,
      ∃ (G : Ideal (𝓞 F)) (W : ℝ), G ≠ ⊥ ∧ 0 ≤ W ∧
      (∀ y : F, ((∃ t a b, y = MvPolynomial.eval (fun z => (grid v z (i z) : F))
          (shift v t a b)) ∨ (∃ a b, y = out a b) ∨ (∃ a b, y = input a b)) →
        y = 0 ∨ ∃ (d : ℕ) (s : Finset ℕ) (a : ℕ → F) (m : ℕ → ℤ) (A R : ℝ),
          d ≠ 0 ∧ d ∣ M ∧ y = (∑ j ∈ s, a j * (m j : F)) / (d : F) ∧ 0 ≤ A ∧
          (∀ j ∈ s, IdealClears G (a j)) ∧
          (∀ (σ : F →ₐ[ℚ] ℂ) j, j ∈ s → ‖σ (a j)‖ ≤ A) ∧
          (∀ j ∈ s, ‖(m j : ℂ)‖ ≤ R) ∧ (s.card : ℝ) * (A * R) ≤ W) ∧
      normalizedLogNorm ((G * Ideal.span ({(M : 𝓞 F)} : Set (𝓞 F)))^(n+2)) / Real.log 2 +
        Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n)) ≤ budget) :
    ∀ v ∈ places, ∀ i : V → Fin size,
      JointOperators (fun t => (shift v t).map
        (MvPolynomial.eval (fun z => (grid v z (i z) : F)))) out input budget := by
  apply resumeWeightJointNodes places shift grid out input budget
  intro v hv i
  obtain ⟨G, W, hg, hw, expand, cost⟩ := bounds v hv i
  have hspan : Ideal.span ({(M : 𝓞 F)} : Set (𝓞 F)) ≠ ⊥ := by
    intro hzero
    have hz : (M : 𝓞 F) = 0 := Ideal.span_singleton_eq_bot.mp hzero
    apply hM
    exact_mod_cast hz
  refine ⟨G * Ideal.span ({(M : 𝓞 F)} : Set (𝓞 F)), W, mul_ne_zero hg hspan,
    hw, ?_, cost⟩
  intro y hy
  rcases expand y hy with rfl | ⟨d, s, a, m, A, R, hd, hm, rfl, ha, clear, height, gridBound, cap⟩
  · constructor
    · intro b hb
      exact ⟨0, by simp⟩
    · intro σ
      simpa using hw
  · obtain ⟨hc, he⟩ := resumeWeightIntegralExpansion G s a m clear A R ha height gridBound
    exact towerNextDivided hd hm ⟨hc, fun σ => (he σ).trans cap⟩

#print axioms actualTowerNextNodes
end Q484.OnePlaceFull

