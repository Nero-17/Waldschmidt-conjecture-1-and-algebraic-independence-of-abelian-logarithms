import Q484.Unnumbered.OmegaOpenInfiniteN6

namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 1200000

theorem omegaOrdinaryAnchorN6 [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    (U : (powerBaseObject E).variety.left.Opens)
    (hu : (U : Set (powerBaseObject E).variety.left).Nonempty) :
    ∃ u : (powerBaseObject E).points, pointSupport (powerBaseObject E).variety u.toMul ∈ U ∧
      ∃ (x y : Ω) (h : (descentCurve Ω).Nonsingular x y), y ≠ 0 ∧
        c.coordinates.t Ω ((extendedPoints E).symm u) = .some x y h := by
  let e := (extendedPoints E).symm.trans (c.coordinates.t Ω)
  let P : (descentCurve Ω).Point := .mk ((descentCurveEquation 0 0).mpr (by norm_num))
  let Q : (descentCurve Ω).Point := .mk ((descentCurveEquation 1 0).mpr (by norm_num))
  let R : (descentCurve Ω).Point := .mk ((descentCurveEquation (-1) 0).mpr (by norm_num))
  have hf : Set.Finite ({0,P,Q,R} : Set (descentCurve Ω).Point) :=
    (((Set.finite_singleton R).insert Q).insert P).insert 0
  by_contra hn
  apply omegaOpenInfiniteN6 E c U hu
  apply (hf.preimage e.injective.injOn).subset
  intro u hu'
  change e u ∈ ({0,P,Q,R} : Set (descentCurve Ω).Point)
  cases he : e u with
  | zero => exact Set.mem_insert _ _
  | some x y h =>
    by_cases hy : y = 0
    · subst y
      have eqn := (descentCurveEquation x 0).mp h.1
      have heq : x * (x - 1) * (x + 1) = 0 := by linear_combination -eqn
      rcases mul_eq_zero.mp heq with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · subst x
          exact Or.inr (Or.inl rfl)
        · have hx := sub_eq_zero.mp h2
          subst x
          exact Or.inr (Or.inr (Or.inl rfl))
      · have hx : x = -1 := eq_neg_of_add_eq_zero_left h1
        subst x
        exact Or.inr (Or.inr (Or.inr rfl))
    · exact (hn ⟨u,hu',x,y,h,hy,he⟩).elim

#print axioms omegaOrdinaryAnchorN6
end Q484.Unnumbered
