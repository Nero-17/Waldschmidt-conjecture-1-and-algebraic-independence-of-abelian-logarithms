import JAllGrid
namespace Q484.OneEquation
open MvPolynomial
theorem same_grid_orbit_all_prolongations {L K Vars I θ A : Type}
    [Field L] [Field K] [Algebra ℚ K] [Algebra L K] [Algebra L ℂ]
    [Fintype I] [Fintype Vars] [Fintype θ]
    (P : Matrix I I (MvPolynomial Vars L)) (T : Matrix I I (MvPolynomial θ ℚ))
    (D : Matrix I I ℂ) (h w : I → ℂ) (C : ℝ) (s : ℕ)
    (orbit : ∀ z : Vars → ℂ, ∃ u : θ → ℂ,
      D.mulVec ((P.map (eval₂Hom (algebraMap L ℂ) z)).mulVec h) =
        (T.map (eval₂Hom (Rat.castHom ℂ) u)).mulVec w ∧ ‖u‖ ≤ C * (1 + ‖z‖) ^ s)
    (grid : A → Vars → ℤ) :
    ∃ u : A → θ → ℂ, ∀ a,
      ‖u a‖ ≤ C * (1 + ‖fun t => (grid a t : ℂ)‖) ^ s ∧
      ∀ φ : K →ₐ[ℚ] ℂ, (∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) →
        D.mulVec ((P.map (fun p => φ (MvPolynomial.eval (fun t => (grid a t : K))
          (MvPolynomial.map (algebraMap L K) p)))).mulVec h) =
          (T.map (eval₂Hom (Rat.castHom ℂ) (u a))).mulVec w := by
  choose u hu hbound using fun a => orbit (fun t => (grid a t : ℂ))
  refine ⟨u, fun a => ⟨hbound a, ?_⟩⟩
  intro φ hext
  have hmatrix : P.map (fun p => φ (MvPolynomial.eval (fun t => (grid a t : K))
          (MvPolynomial.map (algebraMap L K) p))) =
      P.map (eval₂Hom (algebraMap L ℂ) (fun t => (grid a t : ℂ))) := by
    apply Matrix.ext
    intro i j
    exact allGrid_eval φ hext (grid a) (P i j)
  rw [hmatrix]
  exact hu a
end Q484.OneEquation
