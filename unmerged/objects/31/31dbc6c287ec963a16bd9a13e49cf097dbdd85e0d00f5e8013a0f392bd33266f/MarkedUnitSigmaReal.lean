import Q484.HeightFull.MarkedUnitSigmaTranslate

namespace Q484.Height.SigmaExtension
open Q484.Height.MarkedUnit

variable {A L C : Type} [AddCommGroup A] [AddCommGroup C] [Field L] [Algebra L ℂ]
    (E : SigmaExtension A L) (ι : A →+ C) (u : ℂ →+ C)
    {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (log : A → ℂ) (law : ∀ a, u (log a) = ι a)
    (realize : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))

include h exactness law realize in
theorem sigma_sectionReal (q a b : A) (w x y : ℂ)
    (ew : u w = ι q) (ex : u x = ι a) (ey : u y = ι b) :
    algebraMap L ℂ (sectionFactor (E.projection q) (E.kernelValue q)
      (E.zeroSection q) (fun _ => rfl) a b : L) = sigmaMultiply S x y w := by
  rw [E.sigma_sectionFactor,realize]
  exact h.mult_replace u exactness ((law a).trans ex.symm)
    ((law b).trans ey.symm) ((law q).trans ew.symm)

include h exactness law in
theorem of_periods_sectionReal
    (rat : ∀ a b c, ∃ x : L, algebraMap L ℂ x = sigmaMultiply S (log a) (log b) (log c))
    (q : A) :
    let D := of_periods L S h ι u exactness log law rat
    ∀ a b, a ≠ 0 → b ≠ 0 → a+b ≠ 0 → a+q ≠ 0 → b+q ≠ 0 → a+b+q ≠ 0 →
      ∀ w x y, u w = ι q → u x = ι a → u y = ι b →
      algebraMap L ℂ (sectionFactor (D.projection q) (D.kernelValue q)
        (D.zeroSection q) (fun _ => rfl) a b : L) = sigmaMultiply S x y w := by
  intro D a b _ _ _ _ _ _
  exact D.sigma_sectionReal ι u h exactness log law
    (of_periods_value L S h ι u exactness log law rat) q a b

#print axioms sigma_sectionReal
#print axioms of_periods_sectionReal
end Q484.Height.SigmaExtension
