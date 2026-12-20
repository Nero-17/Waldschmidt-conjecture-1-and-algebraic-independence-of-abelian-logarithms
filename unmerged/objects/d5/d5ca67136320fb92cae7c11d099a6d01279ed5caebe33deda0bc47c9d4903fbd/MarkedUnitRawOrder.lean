import Q484.HeightFull.MarkedUnitRawPeriod
namespace Q484.Height.SigmaPeriods
open scoped Classical
variable {S : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
include h
theorem raw_shift_order (x a : ℂ) :
    analyticOrderAt (fun z => S (z+a)) x = if S (x+a) = 0 then 1 else 0 := by
  have ha : AnalyticAt ℂ (fun z => S (z+a)) x :=
    (h.diff.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  split
  next hz =>
    apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    rw [deriv_comp_add_const]
    exact h.simple _ hz
  next hz => exact ha.analyticOrderAt_eq_zero.mpr hz

omit h in
private theorem ordMul {f g : ℂ → ℂ} {x : ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    analyticOrderAt (fun z => f z * g z) x = analyticOrderAt f x + analyticOrderAt g x :=
  analyticOrderAt_mul hf hg

theorem raw_num_order (x v q : ℂ) (hv : S v ≠ 0) (hq : S q ≠ 0) :
    analyticOrderAt (fun z => sigmaRawNum S z v q) x =
      (if S x = 0 then 1 else 0) + (if S (x+v+q) = 0 then 1 else 0) := by
  have a := h.diff.analyticAt x
  have b : AnalyticAt ℂ (fun _ : ℂ => S v) x := analyticAt_const
  have c : AnalyticAt ℂ (fun _ : ℂ => S q) x := analyticAt_const
  have d : AnalyticAt ℂ (fun z => S (z+(v+q))) x :=
    (h.diff.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  simp only [sigmaRawNum,add_assoc]
  have ab : AnalyticAt ℂ (fun z => S z * S v) x := a.mul b
  have abc : AnalyticAt ℂ (fun z => S z * S v * S q) x := ab.mul c
  rw [ordMul abc d,ordMul ab c,ordMul a b,
    b.analyticOrderAt_eq_zero.mpr hv,c.analyticOrderAt_eq_zero.mpr hq,
    add_zero,add_zero,h.raw_shift_order]
  simpa using congrArg (fun n => n + (if S (x+(v+q)) = 0 then 1 else 0)) (h.raw_shift_order x 0)

theorem raw_den_order (x v q : ℂ) (hvq : S (v+q) ≠ 0) :
    analyticOrderAt (fun z => sigmaRawDen S z v q) x =
      (if S (x+q) = 0 then 1 else 0) + (if S (x+v) = 0 then 1 else 0) := by
  have a (t : ℂ) : AnalyticAt ℂ (fun z => S (z+t)) x :=
    (h.diff.analyticAt _).comp (analyticAt_id.add analyticAt_const)
  have b : AnalyticAt ℂ (fun _ : ℂ => S (v+q)) x := analyticAt_const
  unfold sigmaRawDen
  have ab : AnalyticAt ℂ (fun z => S (z+q) * S (v+q)) x := (a q).mul b
  rw [ordMul ab (a v),ordMul (a q) b,b.analyticOrderAt_eq_zero.mpr hvq,
    add_zero,h.raw_shift_order,h.raw_shift_order]
#print axioms raw_num_order
#print axioms raw_den_order
end Q484.Height.SigmaPeriods
