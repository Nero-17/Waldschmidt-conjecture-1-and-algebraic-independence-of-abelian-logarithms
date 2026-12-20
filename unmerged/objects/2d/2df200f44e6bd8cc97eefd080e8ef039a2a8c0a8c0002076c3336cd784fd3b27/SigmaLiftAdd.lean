import Q484.HeightFull.SigmaCocycle

namespace Q484.Height
noncomputable section
variable {G C : Type} [AddCommGroup G] [AddCommGroup C]
    {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (u : ℂ →+ C) (p : G →+ C) (t : ℂ →+ ℂ) (q : ℂ) (coeff : G → ℂ)

def sigmaLift (S : ℂ → ℂ) (y : G) (z a w : ℂ) : Prop :=
  u z = p y ∧ a = t z ∧ Complex.exp (w - a*q) = coeff y * sigmaInverse S z q

variable (periods : SigmaPeriods S Λ quasi)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (ht : ∀ a, t (Λ a) = quasi a)
    (law : ∀ y x z v, u z = p y → u v = p x →
      coeff (y+x) = coeff y * coeff x * sigmaMultiply S z v q)
    (unit : coeff 0 = 1)

include periods in
theorem sigmaLift_exists (onto : Function.Surjective u) (nz : ∀ y, coeff y ≠ 0) (y : G) :
    ∃ z a w, sigmaLift u p t q coeff S y z a w := by
  obtain ⟨z,hz⟩ := onto (p y)
  refine ⟨z,t z,Complex.log (coeff y * sigmaInverse S z q) + t z*q,hz,rfl,?_⟩
  rw [add_sub_cancel_right,Complex.exp_log]
  exact mul_ne_zero (nz y) (div_ne_zero (mul_ne_zero (periods.nz _) (periods.nz _)) (periods.nz _))

include periods law in
theorem sigmaLift_mul (y x : G) (z v : ℂ) (hz : u z = p y) (hv : u v = p x) :
    coeff (y+x) * sigmaInverse S (z+v) q =
      coeff y * sigmaInverse S z q * (coeff x * sigmaInverse S v q) := by
  have nz : sigmaInverse S (z+v) q ≠ 0 :=
    div_ne_zero (mul_ne_zero (periods.nz _) (periods.nz _)) (periods.nz _)
  rw [law y x z v hz hv,sigmaMultiply,mul_assoc,div_mul_cancel₀ _ nz]
  ring

include periods law in
theorem sigmaLift_add {y x : G} {z a w v b r : ℂ}
    (hy : sigmaLift u p t q coeff S y z a w) (hx : sigmaLift u p t q coeff S x v b r) :
    sigmaLift u p t q coeff S (y+x) (z+v) (a+b) (w+r) := by
  refine ⟨by rw [map_add,hy.1,hx.1,map_add],by rw [map_add,hy.2.1,hx.2.1],?_⟩
  rw [show w+r-(a+b)*q = w-a*q+(r-b*q) by ring,Complex.exp_add,hy.2.2,hx.2.2,
    sigmaLift_mul u p q coeff periods law y x z v hy.1 hx.1]

include periods law in
theorem sigmaLift_sub {y x : G} {z a w v b r : ℂ}
    (hy : sigmaLift u p t q coeff S y z a w) (hx : sigmaLift u p t q coeff S x v b r) :
    sigmaLift u p t q coeff S (y-x) (z-v) (a-b) (w-r) := by
  have he : u (z-v) = p (y-x) := by rw [map_sub,hy.1,hx.1,map_sub]
  refine ⟨he,by rw [map_sub,hy.2.1,hx.2.1],?_⟩
  apply mul_right_cancel₀ (Complex.exp_ne_zero (r-b*q))
  rw [← Complex.exp_add,show w-r-(a-b)*q+(r-b*q)=w-a*q by ring,hy.2.2,hx.2.2,
    ← sigmaLift_mul u p q coeff periods law (y-x) x (z-v) v he hx.1,sub_add_cancel,sub_add_cancel]

include periods exactness ht unit in
theorem sigmaLift_period {z a w : ℂ} (h : sigmaLift u p t q coeff S 0 z a w) :
    ∃ (v : ℤ × ℤ) (m : ℤ), z = Λ v ∧ a = quasi v ∧ w = m * (2 * Real.pi * Complex.I) := by
  obtain ⟨v,hv⟩ := (exactness z).mp (h.1.trans (map_zero p))
  have ha := h.2.1.trans ((congrArg t hv.symm).trans (ht v))
  have e := periods.left 0 q v
  rw [zero_add,periods.axis,one_mul] at e
  have hw := h.2.2
  rw [unit,one_mul,← hv,ha,e,sub_eq_add_neg,Complex.exp_add] at hw
  have hw1 := mul_right_cancel₀ (Complex.exp_ne_zero (-(quasi v*q))) (hw.trans (one_mul _).symm)
  obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp hw1
  exact ⟨v,m,hv.symm,ha,hm⟩

include periods in
theorem sigmaLift_torus (y : G) (hy : p y = 0) (c : ℂ) (hc : c ≠ 0) (hv : coeff y = c) :
    sigmaLift u p t q coeff S y 0 0 (Complex.log c) := by
  refine ⟨by rw [map_zero,hy],(map_zero t).symm,?_⟩
  rw [zero_mul,sub_zero,Complex.exp_log hc,hv,periods.axis,mul_one]

include periods in
theorem sigmaLift_section (onto : Function.Surjective u) (nz : ∀ y, coeff y ≠ 0)
    (y : G) (hy : coeff y = 1) :
    ∃ z a w, sigmaLift u p t q coeff S y z a w ∧ Complex.exp (w-a*q) = sigmaInverse S z q := by
  obtain ⟨z,a,w,h⟩ := sigmaLift_exists u p t q coeff periods onto nz y
  exact ⟨z,a,w,h,by rw [h.2.2,hy,one_mul]⟩

#print axioms sigmaLift_period
#print axioms sigmaLift_section
end
end Q484.Height
