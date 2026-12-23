import Mathlib
namespace Q484.PackSeven

theorem n7_fixed_polynomial_representatives {K L R I J : Type*}
    [Field K] [Field L] [CommRing R] [Algebra K R] [Algebra K L]
    [Fintype I] [Fintype J] (X : I → R)
    (hX : Function.Surjective (MvPolynomial.aeval (R := K) X)) (b : J → R) :
    ∃ P : J → MvPolynomial I K, (∀ j, MvPolynomial.aeval X (P j) = b j) ∧
      ∀ F : R →ₐ[K] L, ∀ j, F (b j) =
        MvPolynomial.eval₂Hom (algebraMap K L) (fun i => F (X i)) (P j) := by
  classical
  choose P hP using fun j => hX (b j)
  refine ⟨P,hP,?_⟩
  intro F j
  have he : F.toRingHom.comp (MvPolynomial.aeval (R := K) X).toRingHom =
      MvPolynomial.eval₂Hom (algebraMap K L) (fun i => F (X i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [AlgHom.commutes]
    · intro i
      simp
  rw [← hP j]
  exact DFunLike.congr_fun he (P j)

end Q484.PackSeven
