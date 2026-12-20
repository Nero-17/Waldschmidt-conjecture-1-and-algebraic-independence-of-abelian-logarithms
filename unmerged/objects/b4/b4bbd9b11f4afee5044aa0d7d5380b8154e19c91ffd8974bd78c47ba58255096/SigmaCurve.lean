import Q484.HeightFull.SigmaAction
import Q484.HeightFull.SigmaPointLift
import Q484.HeightFull.SigmaExtensionTransport
import Q484.Height.WeierstrassCartier

namespace Q484.Height
open Q484.HeightGrid WeierstrassCurve.Affine
noncomputable section
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    (W : WeierstrassCurve.Affine K) (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {S A X Y ζ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (d : SlopeDisc S A X Y ζ ⊤)
    (u : ℂ →+ Point ((W.baseChange L).baseChange ℂ))
    (aff : ∀ t, S t ≠ 0 → ∃ he, u t = Point.some (X t) (Y t/2) he)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)

include h₁ h₂ h₃ h d aff exactness zeroes in
theorem sigma_weierstrass
    (log : Point (W.baseChange L) → ℂ)
    (law : ∀ a, u (log a) = complexPointEmbedding W L a) :
    letI := weierstrassAction W L
    ∃ E : SigmaExtension (Point (W.baseChange L)) L,
      (∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
        sigmaMultiply S (log a) (log b) (log c)) ∧
      ∀ (g : L ≃ₐ[K] L) a b c, ((E.μ (g • a) (g • b) (g • c)).toMul : L) =
        g ((E.μ a b c).toMul : L) := by
  letI := weierstrassAction W L
  have rat := sigma_multipliers h d (complexPointEmbedding W L) u exactness zeroes log law L
    (SigmaPeriods.affine_coord W h₁ h₂ h₃ h d u aff)
  let E := SigmaExtension.of_periods L S h (complexPointEmbedding W L) u exactness log law rat
  have value : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c) :=
    SigmaExtension.of_periods_value L S h (complexPointEmbedding W L) u exactness log law rat
  refine ⟨E,value,?_⟩
  intro g a b c
  let f : Point (W.baseChange L) →+ Point (W.baseChange L) := Point.map (W' := W) g.toAlgHom
  have mono : Function.Injective f := by
    intro x y eq
    change g • x = g • y at eq
    simpa using congrArg (fun z => g⁻¹ • z) eq
  obtain ⟨t,ht,hg⟩ := h.mult_match g d (complexPointEmbedding W L) u exactness zeroes log law
    (complexPointEmbedding_injective W L) f mono
    (SigmaPeriods.affine_gal_lift W h₁ h₂ h₃ h d u aff g zeroes) a b c
  have eq : t = ((E.μ a b c).toMul : L) :=
    (algebraMap L ℂ).injective (ht.trans (value _ _ _).symm)
  subst t
  exact (algebraMap L ℂ).injective ((value _ _ _).trans hg.symm)

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits

include h₁ h₂ h₃ h d aff exactness zeroes in
theorem sigma_kernel_extension (surj : Function.Surjective u) :
    ∃ E : SigmaExtension (Point (W.baseChange L)) L,
      Nonempty (E.model.RationalFrame (complexPointEmbedding W L) u S) ∧
      ∀ (N : ℕ) (g : weierstrassKernel W L N) a b c,
        E.μ (g • a) (g • b) (g • c) = g • E.μ a b c := by
  choose log law using fun a => surj (complexPointEmbedding W L a)
  obtain ⟨E,value,equiv⟩ := sigma_weierstrass W h₁ h₂ h₃ h d u aff exactness zeroes log law
  refine ⟨E,⟨E.rationalFrame _ _ _ log law value⟩,?_⟩
  intro N g a b c
  apply Additive.toMul.injective
  apply Units.ext
  exact equiv g.val a b c

#print axioms sigma_kernel_extension
end
end Q484.Height
