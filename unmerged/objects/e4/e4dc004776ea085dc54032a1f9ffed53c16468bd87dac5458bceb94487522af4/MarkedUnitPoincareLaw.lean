import Q484.HeightFull.MarkedUnitPoincareCover
namespace Q484.Height.PoincareCover
noncomputable section
variable {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} {C : Type} [AddCommGroup C]
  (h : SigmaPeriods S Λ η) (u : ℂ →+ C)
  (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)

def first (x y : Lift) : Lift := ⟨x.z+y.z,x.w,x.t*y.t,mul_ne_zero x.nz y.nz⟩
def second (x y : Lift) : Lift := ⟨x.z,x.w+y.w,x.t*y.t,mul_ne_zero x.nz y.nz⟩

include h in
theorem first_coeff (x y : Lift) (e : x.w = y.w) :
    coeff S (first x y) = coeff S x * coeff S y * sigmaMultiply S x.z y.z x.w := by
  change x.t*y.t / sigmaInverse S (x.z+y.z) x.w = _
  rw [coeff,coeff,← e,sigmaMultiply,← mul_div_assoc,div_mul_div_comm,
    div_mul_cancel₀ _ (mul_ne_zero (inv_ne h _ _) (inv_ne h _ _))]

include h in
theorem second_coeff (x y : Lift) (e : x.z = y.z) :
    coeff S (second x y) = coeff S x * coeff S y * sigmaMultiply S x.w y.w x.z := by
  have symm (a b : ℂ) : sigmaInverse S a b = sigmaInverse S b a := by
    rw [sigmaInverse,sigmaInverse,add_comm a b,mul_comm]
  change x.t*y.t / sigmaInverse S x.z (x.w+y.w) = _
  rw [coeff,coeff,← e,symm x.z (x.w+y.w),symm x.z x.w,symm x.z y.w,
    sigmaMultiply,← mul_div_assoc,div_mul_div_comm,
    div_mul_cancel₀ _ (mul_ne_zero (inv_ne h _ _) (inv_ne h _ _))]

include h exactness in
theorem descends (x y v w : Lift) (hx : (fibre S u).r x v) (hy : (fibre S u).r y w) :
    (x.w = y.w → v.w = w.w → (fibre S u).r (first x y) (first v w)) ∧
    (x.z = y.z → v.z = w.z → (fibre S u).r (second x y) (second v w)) := by
  change (u x.z,u x.w,coeff S x) = (u v.z,u v.w,coeff S v) at hx
  change (u y.z,u y.w,coeff S y) = (u w.z,u w.w,coeff S w) at hy
  simp only [Prod.mk.injEq] at hx hy
  constructor
  · intro a b
    change (u (x.z+y.z),u x.w,coeff S (first x y)) =
      (u (v.z+w.z),u v.w,coeff S (first v w))
    rw [first_coeff h x y a,first_coeff h v w b,map_add,map_add,hx.1,hy.1,hx.2.1,
      hx.2.2,hy.2.2,h.mult_replace u exactness hx.1 hy.1 hx.2.1]
  · intro a b
    change (u x.z,u (x.w+y.w),coeff S (second x y)) =
      (u v.z,u (v.w+w.w),coeff S (second v w))
    rw [second_coeff h x y a,second_coeff h v w b,map_add,map_add,hx.1,hx.2.1,hy.2.1,
      hx.2.2,hy.2.2,h.mult_replace u exactness hx.2.1 hy.2.1 hx.1]

theorem interchange (x y v w : Lift) :
    first (second x y) (second v w) = second (first x v) (first y w) := by
  simp only [first,second,mul_mul_mul_comm x.t y.t v.t w.t]

#print axioms descends
#print axioms interchange
end
end Q484.Height.PoincareCover
