import Q484.HeightFull.MarkedUnitSigma
import Q484.HeightFull.MarkedUnitTranslate

namespace Q484.Height.SigmaExtension
open Q484.Height.MarkedUnit

variable {A L : Type} [AddCommGroup A] [Field L] (E : SigmaExtension A L) (b : A)

theorem sigma_sectionFactor (x y : A) :
    sectionFactor (E.projection b) (E.kernelValue b) (E.zeroSection b)
      (fun _ => rfl) x y = (E.μ x y b).toMul := by
  change (E.zeroSection b x + E.zeroSection b y - E.zeroSection b (x+y)).value.toMul = _
  rw [E.sub_value_same b, add_value]
  · change ((0 : Additive Lˣ) + 0 + E.μ x y b - 0).toMul = _
    rw [zero_add, zero_add, sub_zero]
  · rfl

theorem sigma_translatedChange (a x : A) :
    sectionChange (E.projection b) (E.kernelValue b) (translatedSection (E.zeroSection b))
      (translatedSection_proj (E.projection b) (E.zeroSection b) (fun _ => rfl))
      (E.zeroSection b) (fun _ => rfl) a x = (E.μ a (x-a) b).toMul := by
  exact (translatedChange (E.projection b) (E.kernelValue b) (E.zeroSection b) (fun _ => rfl) a x).trans (E.sigma_sectionFactor b a (x-a))

theorem sigma_translatedUnit (a : A) (y : E.Point b) :
    sectionUnit (E.projection b) (E.kernelValue b) (translatedSection (E.zeroSection b))
      (translatedSection_proj (E.projection b) (E.zeroSection b) (fun _ => rfl))
      a y = y.value.toMul / (E.μ a (y.base-a) b).toMul := by
  apply (eq_div_iff_mul_eq').2
  rw [← E.sigma_markedCoordinate b y, ← E.sigma_translatedChange b a y.base]
  exact (sectionSwitch (E.projection b) (E.kernelValue b) (translatedSection (E.zeroSection b))
    (translatedSection_proj (E.projection b) (E.zeroSection b) (fun _ => rfl))
    (E.zeroSection b) (fun _ => rfl) a y).symm

theorem sigma_translatedError (a d c x y : A) :
    sectionError (E.projection b) (E.kernelValue b) (translatedSection (E.zeroSection b))
      (translatedSection_proj (E.projection b) (E.zeroSection b) (fun _ => rfl))
      a d c x y =
    (E.μ a d b).toMul * (E.μ (x-a) (y-d) b).toMul *
      ((E.μ (a+d) (x+y-(a+d)) b).toMul / (E.μ c (x+y-c) b).toMul) := by
  refine (translatedError_any (E.projection b) (E.kernelValue b) (E.zeroSection b) (fun _ => rfl) a d c x y).trans ?_
  simp only [E.sigma_sectionFactor]

#print axioms sigma_sectionFactor
#print axioms sigma_translatedChange
#print axioms sigma_translatedUnit
#print axioms sigma_translatedError
end Q484.Height.SigmaExtension


