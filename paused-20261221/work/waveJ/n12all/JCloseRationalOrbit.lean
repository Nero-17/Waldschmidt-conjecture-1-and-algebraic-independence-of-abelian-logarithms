import JConnectOrbitMatrix
namespace Q484.OneEquation
open MvPolynomial
theorem rational_orbit_on_integral_grids {L K θ I A : Type}
    [Field L] [Field K] [Algebra ℚ L] [Algebra ℚ K] [Algebra L K] [Algebra L ℂ]
    [Fintype I] [Fintype θ]
    (T : Matrix I I (MvPolynomial θ ℚ)) (w : I → ℂ) (grid : A → θ → ℤ) :
    ∀ a, ∀ φ : K →ₐ[ℚ] ℂ, (∀ x : L, φ (algebraMap L K x) = algebraMap L ℂ x) →
      ((T.map (MvPolynomial.map (algebraMap ℚ L))).map
        (fun p => φ (MvPolynomial.eval (fun t => (grid a t : K))
          (MvPolynomial.map (algebraMap L K) p)))).mulVec w =
        (T.map (eval₂Hom (Rat.castHom ℂ) (fun t => (grid a t : ℂ)))).mulVec w := by
  intro a φ hext
  have eq : (eval₂Hom (algebraMap L ℂ) (fun t => (grid a t : ℂ))).comp
        (MvPolynomial.map (algebraMap ℚ L)) =
      eval₂Hom (Rat.castHom ℂ) (fun t => (grid a t : ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro q
      simp
    · intro i
      simp
  apply congrArg (fun M : Matrix I I ℂ => M.mulVec w)
  apply Matrix.ext
  intro i j
  exact (allGrid_eval φ hext (grid a) (MvPolynomial.map (algebraMap ℚ L) (T i j))).trans
    (DFunLike.congr_fun eq (T i j))
end Q484.OneEquation
