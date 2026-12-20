import Q484.SignedFull.SingleMaskedJoint22

namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical

theorem singleMaskedError23 {V U X Y S F : Type} [Fintype Y] [Field F]
    {K : V → Type} [∀ v, NormedField (K v)] {d J : ℕ}
    (σ : ∀ v, F →+* K v) (z : ∀ v, S → K v)
    (pull : Y → X) (ok : X → Prop) (keep : V → Multiplicative X → Prop)
    (except : V → Finset (Multiplicative Y)) (R P recv : ℝ)
    (a : U → Y → (Fin d → ℕ) → F)
    (poly : U → Y → (Fin d → ℕ) → MvPolynomial S F) (shift : V → Equiv.Perm Y)
    (small : ∀ v, (except v).card * ⌊R⌋₊^40 ≤ Fintype.card (Multiplicative Y))
    (good : ∀ v y, y ∉ except v →
      keep v (Multiplicative.ofAdd (pull y.toAdd)) ∧ ok (pull y.toAdd))
    (paid : ∀ v u y, keep v (Multiplicative.ofAdd (pull y)) → ok (pull y) →
      ∀ j, (∑ t, j t) ≤ J →
        ‖σ v (a u y j) - eval (z v) (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤
          (2:ℝ)^(-40*P) ∧ ‖σ v (a u y j)‖ ≤ (2:ℝ)^recv) :
    let mask := fun v (_ : U) => (except v).map (Multiplicative.toAdd : Multiplicative Y ≃ Y).toEmbedding
    (∀ v u y, y ∉ mask v u → ok (pull y)) ∧
    (∀ v u, (mask v u).card * ⌊R⌋₊^40 ≤ Fintype.card Y) ∧
    (∀ v u y, y ∉ mask v u → ∀ j, (∑ t, j t) ≤ J →
      ‖σ v (a u y j) - eval (z v) (MvPolynomial.map (σ v) (poly u (shift v y) j))‖ ≤
        (2:ℝ)^(-40*P)) ∧
    (∀ v u y, y ∉ mask v u → ∀ j, (∑ t, j t) ≤ J → ‖σ v (a u y j)‖ ≤ (2:ℝ)^recv) := by
  intro mask
  have both : ∀ v u y, y ∉ mask v u → keep v (Multiplicative.ofAdd (pull y)) ∧ ok (pull y) := by
    intro v u y hy
    apply good v (Multiplicative.ofAdd y)
    exact fun h => hy (Finset.mem_map.mpr ⟨_, h, rfl⟩)
  refine ⟨fun v u y hy => (both v u y hy).2, ?_, ?_, ?_⟩
  · intro v u
    unfold mask
    rw [Finset.card_map, ← Fintype.card_congr (Multiplicative.toAdd : Multiplicative Y ≃ Y)]
    exact small v
  · intro v u y hy j hj
    exact (paid v u y (both v u y hy).1 (both v u y hy).2 j hj).1
  · intro v u y hy j hj
    exact (paid v u y (both v u y hy).1 (both v u y hy).2 j hj).2

#print axioms singleMaskedError23
end Q484.HeightGrid
