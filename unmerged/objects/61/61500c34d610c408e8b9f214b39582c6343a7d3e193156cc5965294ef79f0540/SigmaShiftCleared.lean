import Q484.HeightFull.ChartSlopeDisc
namespace Q484.HeightGrid
open Filter Topology
set_option maxHeartbeats 1600000
variable {S A X Y ζ : ℂ → ℂ}

theorem sigmaShiftCleared (d : SlopeDisc S A X Y ζ ⊤) (hd : Differentiable ℂ S)
    (x z q : ℂ) :
    S (z+x)*S (q+x)*S (z+q) =
      (deriv S z*S q + S z*deriv S q)*S x*S (z+q+x) +
      S z*S q*(deriv S x*S (z+q+x)-S x*deriv S (z+q+x)) := by
  have plus (a : ℂ) : HasDerivAt (fun t => S (a+t)) (deriv S a) 0 := by
    simpa [Function.comp_def] using (hd (a+0)).hasDerivAt.comp (0:ℂ)
      ((hasDerivAt_id' (0:ℂ)).const_add a)
  have minus : HasDerivAt (fun t => S (x-t)) (-(deriv S x)) 0 := by
    simpa [Function.comp_def] using (hd (x-0)).hasDerivAt.comp (0:ℂ)
      ((hasDerivAt_id' (0:ℂ)).const_sub x)
  have lhs := (((plus (z+q+x)).mul minus).const_mul (S z*S q)).add
    (((plus (z+q)).mul d.one).mul_const (S (z+x)*S (q+x)))
  have rhs := ((plus z).mul (plus q)).const_mul (S (z+q+x)*S x)
  have H := lhs.unique (rhs.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    sigma_fay S A ⊤ d.diff d.odd z q x t trivial trivial trivial trivial))
  simp only [add_zero,sub_zero,d.zero,mul_zero,zero_add,mul_one] at H
  linear_combination H

theorem sigmaShiftUnit (d : SlopeDisc S A X Y ζ ⊤) (hd : Differentiable ℂ S)
    (x t : ℂ) (hx : S x ≠ 0) (z q : ℂ) :
    let V := fun w => S (w+x) / S x * Complex.exp (-t*w)
    S (z+q)*V z*V q =
      (deriv S z*S q + S z*deriv S q)*V (z+q) +
      S z*S q*(deriv V 0*V (z+q)-deriv V (z+q)) := by
  intro V
  have dv (a : ℂ) : deriv V a =
      (deriv S (a+x) - t*S (a+x)) / S x * Complex.exp (-t*a) := by
    have h := (((hd (a+x)).hasDerivAt.comp a ((hasDerivAt_id' a).add_const x)).div_const
      (S x)).mul (((hasDerivAt_id' a).const_mul (-t)).cexp)
    change HasDerivAt V _ a at h
    rw [h.deriv]
    simp only [id_eq,Function.comp_apply]
    ring
  rw [dv,dv]
  simp only [V,zero_add,mul_zero,Complex.exp_zero,mul_one,mul_add,Complex.exp_add]
  field_simp
  linear_combination Complex.exp (-t*z)*Complex.exp (-t*q) * sigmaShiftCleared d hd x z q

#print axioms sigmaShiftUnit
end Q484.HeightGrid
