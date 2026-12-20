import Q484.JointCrystal.PairOrbitMassN7
import Q484.JointCrystal.PairOrbitCombineN7

namespace Q484.JointCrystal
open Q484.Upper Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout
open scoped Classical

theorem pairOrbitMixtureN7 {K Ξ X D F : Type} [Field K] [Fintype X] [DecidableEq X]
    {m₂ k₁ s : ℕ} (Z : Ξ → F → Matrix X X K) (ψ : K →+* ℂ)
    (encode : Fin s × Bool → ((Fin k₁ → ℤ) ⊕ Finset (Fin k₁)) → Ξ)
    (freq : Ξ → Finset F) (coeff : Ξ → F → K)
    (ideal err : Ξ → F → Matrix X X ℂ)
    (extra : ℕ) (sites : Ξ → Finset D) (bad : Ξ → D → Finset X)
    {mass ε : ℝ} (hε : 0 ≤ ε)
    (hc : ∀ j, ∑ f ∈ freq j, ‖ψ (coeff j f)‖ ≤ mass)
    (he : ∀ j, ∀ f ∈ freq j, ∀ x y, ‖err j f x y‖ ≤ ε)
    (outside : ∀ t l, boundedLetter m₂ l → let j := encode t l
      ∀ x, (∀ a ∈ sites j, x ∉ bad j a) → ∀ f ∈ freq j, ∀ y,
        ψ (Z j f x y) = ideal j f x y + err j f x y)
    (budget : ∀ t l, boundedLetter m₂ l → let j := encode t l
      ((sites j).biUnion (bad j)).card ≤ extra) :
    ∀ t l, boundedLetter m₂ l → let j := encode t l
      ∃ L E : Matrix X X ℂ,
        (∑ f ∈ freq j, coeff j f • Z j f).map ψ =
          (∑ f ∈ freq j, ψ (coeff j f) • ideal j f) + L + E ∧
        L.rank ≤ extra ∧ ∀ x y, ‖E x y‖ ≤ mass * ε := by
  have rank := pairOrbitCombineN7 (m₂ := m₂)
    (fun j f => ideal j f + err j f) (fun j f => (Z j f).map ψ)
    (RingHom.id ℂ) encode freq (fun j f => ψ (coeff j f)) extra sites bad
    (fun t l hl => outside t l hl) budget
  intro t l hl j
  let A := ∑ f ∈ freq j, ψ (coeff j f) • (Z j f).map ψ
  let B := ∑ f ∈ freq j, ψ (coeff j f) • ideal j f
  let E := ∑ f ∈ freq j, ψ (coeff j f) • err j f
  have hA : (∑ f ∈ freq j, coeff j f • Z j f).map ψ = A := by
    ext x y
    simp only [A, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul, map_sum, map_mul]
  have hL : (A - (B + E)).rank ≤ extra := by
    have h := rank t l hl
    change (A - (∑ f ∈ freq j, ψ (coeff j f) • (ideal j f + err j f))).rank ≤ extra at h
    simpa only [B, E, smul_add, Finset.sum_add_distrib] using h
  refine ⟨A - (B + E), E, ?_, hL,
    pairOrbitMassN7 (freq j) (fun f => ψ (coeff j f)) (err j) hε (hc j) (he j)⟩
  change (∑ f ∈ freq j, coeff j f • Z j f).map ψ = B + (A - (B + E)) + E
  rw [hA]
  abel

#print axioms pairOrbitMixtureN7
end Q484.JointCrystal

