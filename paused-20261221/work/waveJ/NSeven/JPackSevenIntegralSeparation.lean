import JPackSevenOverlapKernel
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_integral_chart_separation {O V L I : Type} [CommRing O] [CommRing V] [Field L]
    (ι : O →+* V) (v : V →+* L) (hv : Function.Injective v) (S : Set (I → V)) :
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp ι
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    let R := N7ChartRing c x
    let e := fun a : S => v.comp ((chartEval a.val D (integralChartIdeal_eval a.property)).comp
      (n7_chart_inclusion c x))
    (∀ b : R, (∀ a, e a b = 0) → b = 0) ∧
    ∀ t : R, ∀ y : Localization.Away t,
      (∀ a : S, e a t ≠ 0 → ∀ F : Localization.Away t →+* L,
        (∀ b, F (algebraMap R (Localization.Away t) b) = e a b) → F y = 0) → y = 0 := by
  intro D c x R e
  have hs : ∀ b : R, (∀ a, e a b = 0) → b = 0 := by
    intro b hb
    apply n7_chart_injective c x
    rw [map_zero]
    apply n7_chart_vanishes S
    intro a
    apply hv
    rw [map_zero]
    exact hb a
  exact ⟨hs,n7_away_zero e hs⟩

end Q484.PackSeven
