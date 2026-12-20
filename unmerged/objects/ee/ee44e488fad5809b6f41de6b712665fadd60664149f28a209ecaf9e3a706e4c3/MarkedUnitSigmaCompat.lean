import Q484.HeightFull.SigmaExtension

namespace Q484.Height.SigmaExtension
variable {A B C K F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Field K] [Field F] [Algebra K ℂ] [Algebra F ℂ]

theorem sigma_mu_compat (E : SigmaExtension A K) (D : SigmaExtension B F)
    (f : K →+* F) (j : A →+ B) (ι : A →+ C) (ι' : B →+ C) (proj : ℂ →+ C)
    {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : A → ℂ) (log' : B → ℂ)
    (law : ∀ a, proj (log a) = ι a) (law' : ∀ a, proj (log' a) = ι' a)
    (realize : ∀ a b c, algebraMap K ℂ ((E.μ a b c).toMul : K) =
      sigmaMultiply S (log a) (log b) (log c))
    (realize' : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log' a) (log' b) (log' c))
    (comp : ∀ z, algebraMap F ℂ (f z) = algebraMap K ℂ z)
    (comm : ∀ a, ι' (j a) = ι a) (a b c : A) :
    (D.μ (j a) (j b) (j c)).toMul = Units.map f.toMonoidHom (E.μ a b c).toMul := by
  have lift (x : A) : proj (log' (j x)) = proj (log x) := by rw [law',comm,law]
  apply Units.ext
  change ((D.μ (j a) (j b) (j c)).toMul : F) = f ((E.μ a b c).toMul : K)
  apply (algebraMap F ℂ).injective
  rw [comp,realize,realize']
  exact h.mult_replace proj exactness (lift a) (lift b) (lift c)

#print axioms sigma_mu_compat
end Q484.Height.SigmaExtension
