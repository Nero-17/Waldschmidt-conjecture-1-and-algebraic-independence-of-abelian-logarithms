import Q484.Crystal.GraphEncoding

namespace Q484.MixedSlots
open WeierstrassCurve

theorem firstPeriodVeluEquation {R K k : Type*} [CommRing R] [Field K] [Field k]
    (i : R →+* K) (π : R →+* k) (hi : Function.Injective i)
    (M : WeierstrassCurve R) (W : WeierstrassCurve K) (T : WeierstrassCurve k)
    (hw : M.map i = W) (ht : M.map π = T)
    (x y : K) (h : W.toAffine.Equation x y)
    (a b : R) (ha : i a = x) (hb : i b = y) :
    T.toAffine.Equation (π a) (π b) := by
  subst W
  subst T
  subst x
  subst y
  rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
  have e : M.toAffine.Equation a b := by
    rw [WeierstrassCurve.Affine.equation_iff]
    apply hi
    simp only [map_add, map_mul, map_pow] 
    exact h
  rw [WeierstrassCurve.Affine.equation_iff] at e
  have he := congrArg π e
  simp only [map_add, map_mul, map_pow] at he
  exact he

#print axioms firstPeriodVeluEquation
end Q484.MixedSlots
