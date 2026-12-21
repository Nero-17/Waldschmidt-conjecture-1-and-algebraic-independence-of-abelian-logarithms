import JPackSevenChartRing
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {O V I : Type} [CommRing O] [CommRing V]

theorem n7_chart_vanishes (S : Set (I → V))
    (x : MvPolynomial I V ⧸ integralChartIdeal S)
    (hx : ∀ a : S, chartEval a.val (integralChartIdeal S)
      (integralChartIdeal_eval a.property) x = 0) : x = 0 := by
  obtain ⟨u,rfl⟩ := Ideal.Quotient.mk_surjective x
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  apply (integralChartIdeal_mem S u).mpr
  intro a ha
  exact hx ⟨a,ha⟩

private theorem n7_flat_of_evaluations {R B X : Type} [CommRing R] [CommRing B]
    [IsDedekindDomain O] [IsDomain V] [Algebra O R]
    (coeff : O →+* V) (hinj : Function.Injective coeff)
    (t : R →+* B) (ht : Function.Injective t) (e : X → B →+* V)
    (hsep : ∀ y : B, (∀ a, e a y = 0) → y = 0)
    (hc : ∀ a b, e a (t (algebraMap O R b)) = coeff b) :
    Module.Flat O R := by
  letI : Module.IsTorsionFree O R := by
    constructor
    intro b hb
    have hb0 : b ≠ 0 := hb.ne_zero
    have hi : coeff b ≠ 0 := fun h => hb0 (hinj (h.trans (map_zero coeff).symm))
    intro u v huv
    apply ht
    apply sub_eq_zero.mp
    apply hsep
    intro a
    have h := congrArg (fun z => e a (t z)) huv
    simp only [Algebra.smul_def,map_mul,hc] at h
    exact (map_sub (e a) (t u) (t v)).trans (sub_eq_zero.mpr (mul_left_cancel₀ hi h))
  infer_instance

theorem n7_chart_flat [IsDedekindDomain O] [IsDomain V] (ι : O →+* V)
    (hinj : Function.Injective ι) (S : Set (I → V)) :
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    Module.Flat O (N7ChartRing c x) := by
  intro D c x
  refine n7_flat_of_evaluations ι hinj (n7_chart_inclusion c x) (n7_chart_injective c x)
    (fun a : S => chartEval a.val D (integralChartIdeal_eval a.property))
    (n7_chart_vanishes S) ?_
  intro a b
  rw [n7_chart_coefficient]
  exact chartEval_C a.val D (integralChartIdeal_eval a.property) (ι b)

end
end Q484.PackSeven
