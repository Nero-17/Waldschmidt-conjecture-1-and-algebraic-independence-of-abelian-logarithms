import Q484.Geometry.AffineEval

open CategoryTheory AlgebraicGeometry Q484.Geometry Filter Topology
namespace Q484.Curve
noncomputable section
attribute [local instance] sectionAlgebra

/- Conditional card 148. The row and section formulae are the frozen inputs of
JActualTower1728Diagonal. The actual geometric bases, injectivity, and the
application to tower1652Diagonal with the same curve and primitive remain
upstream and downstream obligations, respectively. -/
variable {F L : Type} [Field F] [Field L] [Algebra F L]
  {X : Over (Spec (.of F))} (U : X.left.Opens)
  {Z : Scheme.{0}} (W : Z.Opens) (Δ : X.left ⟶ Z) (hΔ : U ≤ Δ ⁻¹ᵁ W)
  {q : ℕ} (coeffs : Fin q → Γ(Z, W))

theorem recovery148Reconstruct {n : ℕ}
    (forms : (Fin n → F) →ₗ[F] Γ(X.left, U))
    (weights : Fin n → Fin q → F)
    (sections : ∀ k, forms (Pi.single k 1) =
      ∑ i, algebraMap F Γ(X.left, U) (weights k i) * Δ.appLE W U hΔ (coeffs i))
    (v : Fin n → F) :
    forms v = ∑ k, v k • (∑ i, algebraMap F Γ(X.left, U) (weights k i) *
      Δ.appLE W U hΔ (coeffs i)) := by
  have decomp : ∑ k : Fin n, v k • (Pi.single k 1 : Fin n → F) = v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  calc
    forms v = forms (∑ k : Fin n, v k • (Pi.single k 1 : Fin n → F)) :=
      congrArg forms decomp.symm
    _ = _ := by simp only [map_sum, map_smul, sections]

theorem recovery148Pullback {Block : Type*} (a : Block → ℕ)
    (B : Block → Type*) {E : Type*} (trans : (Fin q → L) → E)
    (R : ∀ j, B j → E → (Fin (a j) → L))
    (forms : ∀ j, B j → (Fin (a j) → F) →ₗ[F] Γ(X.left, U))
    (weights : ∀ j, B j → Fin (a j) → Fin q → F)
    (rowFormula : ∀ j b k (u : Fin q → L), R j b (trans u) k =
      ∑ i, algebraMap F L (weights j b k i) * u i)
    (sectionFormula : ∀ j b k, forms j b (Pi.single k 1) =
      ∑ i, algebraMap F Γ(X.left, U) (weights j b k i) * Δ.appLE W U hΔ (coeffs i))
    (x : L → (Over.mk (fieldSpecMap F L) ⟶ X))
    (hx : ∀ z, (x z).left (⊥ : PrimeSpectrum L) ∈ U)
    (j : Block) (b : B j) (k : Fin (a j)) (l : Filter L) :
    ∀ᶠ z in l, R j b (trans (fun i => ambientEval U (x z) (hx z)
      (Δ.appLE W U hΔ (coeffs i)))) k =
      ambientEval U (x z) (hx z) (forms j b (Pi.single k 1)) := by
  apply Filter.Eventually.of_forall
  intro z
  rw [rowFormula, sectionFormula, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, AlgHom.commutes]

#print axioms recovery148Reconstruct
#print axioms recovery148Pullback
end
end Q484.Curve
