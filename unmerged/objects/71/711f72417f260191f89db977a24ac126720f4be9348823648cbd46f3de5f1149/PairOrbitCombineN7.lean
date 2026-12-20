import Q484.JointCrystal.PairOrbitSupportN7

namespace Q484.JointCrystal
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical

theorem pairOrbitCombineN7 {K Ξ X D F : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ} (Z Znew : Ξ → F → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (freq : Ξ → Finset F) (coeff : Ξ → F → K)
    (extra : ℕ) (sites : Ξ → Finset D) (bad : Ξ → D → Finset X)
    (outside : ∀ t l, boundedLetter m₂ l → let j := encode t l
      ∀ x, (∀ a ∈ sites j, x ∉ bad j a) → ∀ f ∈ freq j, ∀ y, Znew j f x y = Z j f x y)
    (budget : ∀ t l, boundedLetter m₂ l → let j := encode t l
      ((sites j).biUnion (bad j)).card ≤ extra) :
    ∀ t l, boundedLetter m₂ l → let j := encode t l
      ((∑ f ∈ freq j, coeff j f • Znew j f).map ψ -
        (∑ f ∈ freq j, coeff j f • Z j f).map ψ).rank ≤ extra := by
  refine pairOrbitSupportN7 (m₂ := m₂)
    (fun j => ∑ f ∈ freq j, coeff j f • Z j f)
    (fun j => ∑ f ∈ freq j, coeff j f • Znew j f)
    ψ encode extra sites bad ?_ budget
  intro t l hl j x hx y
  simp only [Matrix.sum_apply, Matrix.smul_apply]
  apply Finset.sum_congr rfl
  intro f hf
  rw [outside t l hl x hx f hf y]

#print axioms pairOrbitCombineN7
end Q484.JointCrystal
