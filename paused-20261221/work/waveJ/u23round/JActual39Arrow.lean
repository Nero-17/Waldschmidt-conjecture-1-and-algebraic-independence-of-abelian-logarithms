import JActual39GroupCode
namespace Q484.Main
open MvPolynomial
open scoped Classical

theorem actual39_arrow {σ τ R S : Type}
    [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]
    (φ : MvPolynomial σ ℚ →ₐ[ℚ] R) (ψ : MvPolynomial τ ℚ →ₐ[ℚ] S)
    (f : R →ₐ[ℚ] S) (hψ : Function.Surjective ψ) :
    ∃ c : σ → Actual39Polynomial τ,
      let g := fun i => actual39_unpack (c i)
      ψ.comp (MvPolynomial.aeval g) = f.comp φ ∧
      ∀ P : MvPolynomial σ ℚ, φ P = 0 → ψ (MvPolynomial.aeval g P) = 0 := by
  choose g hg using fun i : σ => hψ (f (φ (X i)))
  refine ⟨fun i => actual39_pack (g i), ?_⟩
  simp only [actual39_unpack_pack]
  have he : ψ.comp (MvPolynomial.aeval g) = f.comp φ := by
    ext i
    simpa only [AlgHom.comp_apply, MvPolynomial.aeval_X] using hg i
  refine ⟨he,?_⟩
  intro P hP
  exact (DFunLike.congr_fun he P).trans (by simp [hP])

end Q484.Main
