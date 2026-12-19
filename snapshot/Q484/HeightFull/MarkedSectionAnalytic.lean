import Q484.HeightFull.MarkedUnitSigmaCompat
namespace Q484.Height
variable {A B C K F : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Field K] [Field F] [Algebra K F] [Algebra F ℂ]

theorem markedSectionAnalytic (D : SigmaExtension B F) (j : A →+ B) (ι : B →+ C) (proj : ℂ →+ C)
    {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (exactness : ∀ z, proj z = 0 ↔ ∃ a, Λ a = z)
    (log : B → ℂ) (law : ∀ a, proj (log a) = ι a)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    (emb : K →+* ℂ) (comp : ∀ z, algebraMap F ℂ (algebraMap K F z) = emb z)
    (groundLog : A → ℂ) (groundLaw : ∀ a, proj (groundLog a) = ι (j a))
    (P : A) (μ : A → A → Additive Kˣ)
    (defect : ∀ a b, emb ((μ a b).toMul : K) = sigmaMultiply S (groundLog a) (groundLog b) (groundLog P))
    (a b : A) :
    Additive.ofMul (Units.map (algebraMap K F).toMonoidHom (μ a b).toMul) = D.μ (j a) (j b) (j P) := by
  have lift (x : A) : proj (log (j x)) = proj (groundLog x) := by rw [law,groundLaw]
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap F ℂ).injective
  change algebraMap F ℂ (algebraMap K F ((μ a b).toMul : K)) =
    algebraMap F ℂ ((D.μ (j a) (j b) (j P)).toMul : F)
  rw [comp,defect,realize]
  exact (h.mult_replace proj exactness (lift a) (lift b) (lift P)).symm
#print axioms markedSectionAnalytic
end Q484.Height
