import Q484.HeightFull.MarkedUnitSection
import Q484.HeightFull.SigmaExtensionGroup

namespace Q484.Height.SigmaExtension
open Q484.Height.MarkedUnit

variable {A L J : Type} [AddCommGroup A] [Field L] (E : SigmaExtension A L) (b : A)

def kernelValue : (E.projection b).ker ≃+ Additive Lˣ where
  toFun x := x.val.value
  invFun t := ⟨⟨0,t⟩,rfl⟩
  left_inv x := Subtype.ext (Point.ext (show (0 : A) = x.val.base from
    (show x.val.base = 0 from x.property).symm) rfl)
  right_inv _ := rfl
  map_add' x y := by
    change (x.val + y.val).value = x.val.value + y.val.value
    rw [add_value, show x.val.base = 0 from x.property, E.zero, add_zero]

def zeroSection (x : A) : E.Point b := ⟨x,0⟩

def chartSection (f : J → A → Lˣ) (j : J) (x : A) : E.Point b :=
  ⟨x, Additive.ofMul (f j x)⟩

theorem sub_value_same {x y : E.Point b} (h : x.base = y.base) :
    (x-y).value = x.value - y.value := by
  rw [sub_eq_add_neg, add_value, neg_value, neg_base, h, E.symm y.base (-y.base)]
  abel

variable (f : J → A → Lˣ)

theorem sigma_sectionUnit (j : J) (y : E.Point b) :
    sectionUnit (E.projection b) (E.kernelValue b) (E.chartSection b f)
      (fun _ _ => rfl) j y = y.value.toMul / f j y.base := by
  change (y - E.chartSection b f j y.base).value.toMul = _
  rw [E.sub_value_same b rfl]
  rfl

theorem sigma_sectionError (i j k : J) (x y : A) :
    sectionError (E.projection b) (E.kernelValue b) (E.chartSection b f)
      (fun _ _ => rfl) i j k x y =
      f i x * f j y * (E.μ x y b).toMul / f k (x+y) := by
  change (E.chartSection b f i x + E.chartSection b f j y -
    E.chartSection b f k (x+y)).value.toMul = _
  rw [E.sub_value_same b rfl, add_value]
  rfl

theorem sigma_sectionChange (j : J) (x : A) :
    sectionChange (E.projection b) (E.kernelValue b) (E.chartSection b f)
      (fun _ _ => rfl) (E.zeroSection b) (fun _ => rfl) j x = f j x := by
  change (E.chartSection b f j x - E.zeroSection b x).value.toMul = _
  rw [E.sub_value_same b rfl, show (E.zeroSection b x).value = 0 from rfl, sub_zero]
  rfl

theorem sigma_markedCoordinate (y : E.Point b) :
    markedCoordinate (E.projection b) (E.kernelValue b) (E.zeroSection b)
      (fun _ => rfl) y = y.value.toMul := by
  change (y - E.zeroSection b y.base).value.toMul = _
  rw [E.sub_value_same b rfl, show (E.zeroSection b y.base).value = 0 from rfl, sub_zero]

#print axioms kernelValue
#print axioms sigma_sectionUnit
#print axioms sigma_sectionError
#print axioms sigma_sectionChange
#print axioms sigma_markedCoordinate
end Q484.Height.SigmaExtension
