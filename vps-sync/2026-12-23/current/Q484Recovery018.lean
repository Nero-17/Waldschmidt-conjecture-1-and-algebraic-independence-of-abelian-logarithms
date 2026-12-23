import JPackSevenIntegralSeparation
import JPackSevenOffSequence
open Q484.Main CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem n7_pair_sep {R X L : Type} [CommRing R] [Field L]
    (e : X → R →+* L) (sep : ∀ b : R, (∀ a, e a b = 0) → b = 0) :
    Function.Injective (fun b : R => fun a : X => e a b) ∧
    ∀ t : R, ∀ y z : Localization.Away t,
      (∀ a : X, e a t ≠ 0 → ∀ F : Localization.Away t →+* L,
        (∀ b, F (algebraMap R (Localization.Away t) b) = e a b) → F y = F z) → y = z := by
  constructor
  · intro b d h
    apply sub_eq_zero.mp
    apply sep
    intro a
    rw [map_sub]
    exact sub_eq_zero.mpr (congrFun h a)
  · intro t y z h
    apply sub_eq_zero.mp
    apply n7_away_zero e sep t
    intro a ha F hF
    rw [map_sub]
    exact sub_eq_zero.mpr (h a ha F hF)

theorem n7_recovery018_chart_injective
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (M : IntermediateField ℚ_[p] L) [FiniteDimensional ℚ_[p] M]
    {K I : Type} [Field K] [Algebra K L] [Fintype I]
    (A : AbelianVariety K) (f : A.variety.left ⟶ space I K) (j : I) :
    let S := {v : I → valuationSubring p L | ∃ (Q : A.pointsOver L)
      (h : inChart (Q.toMul.left ≫ f) j),
      ∀ k, (v k : L) = affineCoord (Q.toMul.left ≫ f) j h k}
    let D := integralChartIdeal S
    let c := ((Ideal.Quotient.mk D).comp MvPolynomial.C).comp (n7_integer_map M)
    let x := fun i : I => Ideal.Quotient.mk D (MvPolynomial.X i)
    let R := N7ChartRing c x
    let e := fun a : S => (valuationSubring p L).subtype.comp
      ((chartEval a.val D (integralChartIdeal_eval a.property)).comp (n7_chart_inclusion c x))
    Function.Injective (fun b : R => fun a : S => e a b) ∧
    ∀ t : R, ∀ y z : Localization.Away t,
      (∀ a : S, e a t ≠ 0 → ∀ F : Localization.Away t →+* L,
        (∀ b, F (algebraMap R (Localization.Away t) b) = e a b) → F y = F z) → y = z := by
  intro S D c x R e
  have sep : ∀ b : R, (∀ a, e a b = 0) → b = 0 :=
    (n7_integral_chart_separation (n7_integer_map M) (valuationSubring p L).subtype
      (fun _ _ h => Subtype.ext h) S).1
  exact n7_pair_sep e sep

end Q484.PackSeven
