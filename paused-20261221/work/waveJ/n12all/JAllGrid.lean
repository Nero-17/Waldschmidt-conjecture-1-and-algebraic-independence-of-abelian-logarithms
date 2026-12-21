import Q484.OneEquation.GridSupply

namespace Q484.OneEquation

open MvPolynomial

/-- An extension of the fixed embedding preserves every tensor coordinate
evaluated at the original integer grid point. -/
theorem allGrid_eval {L K Vars : Type} [Field L] [Field K] [Algebra L K]
    [Algebra L ℂ] [Algebra ℚ K] (φ : K →ₐ[ℚ] ℂ)
    (hext : ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x)
    (x : Vars → ℤ) (P : MvPolynomial Vars L) :
    φ (MvPolynomial.eval (fun a => (x a : K))
        (MvPolynomial.map (algebraMap L K) P)) =
      MvPolynomial.eval₂Hom (algebraMap L ℂ) (fun a => (x a : ℂ)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [hext]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
    simp only [map_mul, hp, MvPolynomial.map_X,
      MvPolynomial.eval_X, map_intCast]
    congr 1
    exact (MvPolynomial.eval₂_X (algebraMap L ℂ) (fun i => (x i : ℂ)) a).symm

/-- Restrict the orbit condition on the given grid to its chosen
representatives, keeping both the index and the embedding fixed. -/
theorem allGrid_representatives {L K Vars Place : Type} [Field L] [Field K]
    [Algebra L K] [Algebra L ℂ] [Algebra ℚ K] {sz : ℕ}
    (places : Finset Place) (grid : Place → Vars → Fin sz → ℤ)
    (reps : Place → (Vars → Fin sz) → Finset (K →ₐ[ℚ] ℂ))
    (hext : ∀ v ∈ places, ∀ i, ∀ φ ∈ reps v i,
      ∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x)
    (orbit : Place → (Vars → Fin sz) → (Vars → ℤ) → (K →ₐ[ℚ] ℂ) → Prop)
    (hall : ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ),
      (∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) →
        orbit v i (fun a => grid v a (i a)) φ) :
    ∀ v ∈ places, ∀ (i : Vars → Fin sz) (φ : K →ₐ[ℚ] ℂ),
      φ ∈ reps v i → orbit v i (fun a => grid v a (i a)) φ := by
  intro v hv i φ hφ
  exact hall v hv i φ (hext v hv i φ hφ)

end Q484.OneEquation
