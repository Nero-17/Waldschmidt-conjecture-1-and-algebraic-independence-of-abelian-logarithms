import Q484.SignedFull.SingleMaskedError23

namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical

theorem singleMaskedLocal23 {V U X Y S F : Type} [Fintype Y] [Field F]
    {K : V → Type} [∀ v, NormedField (K v)] {d J : ℕ}
    (σ : ∀ v, F →+* K v) (z : ∀ v, S → K v)
    (pull : Y → X) (ok : X → Prop) (keep : V → Multiplicative X → Prop)
    (except : V → Finset (Multiplicative Y)) (R P recv : ℝ)
    (a : U → Y → (Fin d → ℕ) → F)
    (poly : U → Y → (Fin d → ℕ) → MvPolynomial S F)
    (aligned : V → Equiv.Perm Y → Prop)
    (small : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative Y))
    (good : ∀ v y, y ∉ except v →
      keep v (Multiplicative.ofAdd (pull y.toAdd)) ∧ ok (pull y.toAdd))
    (paid : ∀ v, ∃ shift : Equiv.Perm Y, aligned v shift ∧ ∀ u y,
      keep v (Multiplicative.ofAdd (pull y)) → ok (pull y) →
      ∀ j, (∑ t, j t) ≤ J →
        ‖σ v (a u y j) - eval (z v) (MvPolynomial.map (σ v) (poly u (shift y) j))‖ ≤
          (2:ℝ)^(-40*P) ∧ ‖σ v (a u y j)‖ ≤ (2:ℝ)^recv) :
    ∃ shift : V → Equiv.Perm Y, (∀ v, aligned v (shift v)) ∧
    let mask := fun v (_ : U) => (except v).map (Multiplicative.toAdd : Multiplicative Y ≃ Y).toEmbedding
    (∀ v u y, y ∉ mask v u → ok (pull y)) ∧
    (∀ v u, (mask v u).card * ⌊R⌋₊^40 ≤ Fintype.card Y) ∧
    (∀ v u y, y ∉ mask v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y j) - eval (z v) (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤
        (2:ℝ)^(-40*P)) ∧
    (∀ v u y, y ∉ mask v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recv) := by
  choose shift ha run using paid
  exact ⟨shift, ha, singleMaskedError23 σ z pull ok keep except R P recv a poly shift small good run⟩

#print axioms singleMaskedLocal23
end Q484.HeightGrid
