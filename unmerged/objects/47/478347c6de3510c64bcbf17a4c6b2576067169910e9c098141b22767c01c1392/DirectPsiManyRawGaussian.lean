import Q484.HeightFull.ChosenPsiFamilyIdeal
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth NumberField
open scoped NumberField

theorem psiManyRawGaussian {F V S : Type} [Field F] [NumberField F]
    (φ₀ : F →+* ℂ) (ii : F) (hii : φ₀ ii = Complex.I)
    (p : S → MvPolynomial V F) (D bits : ℕ) (G : ℝ) {R : ℝ}
    (hg : 0 ≤ G) (hdeg : ∀ a, (p a).totalDegree ≤ D)
    (hdy : ∀ a j, ∃ x y : ℤ, (2:F)^bits * (p a).coeff j = (x:F)+(y:F)*ii)
    (hD : (D:ℝ) ≤ R) (hG : G+bits*Real.log 2 ≤ R) :
    (∀ u, gridIdealClear (Ideal.span {((2:𝓞 F)^bits)}) (p u)) ∧
    (∀ u, (p u).totalDegree ≤ D) ∧ (D:ℝ) ≤ R ∧ bits*Real.log 2 ≤ R :=
  ⟨(psiFamilyIdeal p bits (psiFamily_dyadic_clear φ₀ ii hii bits p hdy)).2.2,
    hdeg,hD,(le_add_of_nonneg_left hg).trans hG⟩
#print axioms psiManyRawGaussian
end Q484.Signed.Direct
