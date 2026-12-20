import Q484.Unnumbered.ParameterGoodN6
import Q484.Unnumbered.DifferentialSignN6
import Q484.Curve.StollChart

namespace Q484.Unnumbered
open Q484.Geometry Q484.Rank Q484.Curve CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000

def cubicYChart {K : Type} [Field K] (A : AbelianVariety K)
    (U : A.variety.left.Opens) (hu : pointSupport A.variety A.origin ∈ U)
    (t : Γ(A.variety.left,U)) : A.parameters (Fin 1) := ⟨U,hu,fun _ => t⟩

variable [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
local notation "A" => (powerBaseObject E)

theorem cubic_y_positive
    (U : A.variety.left.Opens) (hu : pointSupport A.variety A.origin ∈ U)
    (t w : Γ(A.variety.left,U))
    (dim : Module.finrank Ω (lieSpace A.variety A.origin) = 1)
    (val : ∀ (x : A.points) (hx : pointSupport A.variety x.toMul ∈ U),
      let P := c.rep Ω ((extendedPoints E).symm x)
      sectionValue U t x.toMul.left hx = -P.val 0 / P.val 1)
    (curve : w = t ^ 3 - t * w ^ 2)
    (gen : ∀ a : Lie.localRing A.variety A.origin,
      ∃ (b : Ω) (r s : Lie.localRing A.variety A.origin),
        a = Lie.constants A.variety A.origin b + r * (cubicYChart A U hu t).germ 0 +
          s * (cubicYChart A U hu w).germ 0)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    let C := cubicYChart A U hu t
    A.goodParameters C ∧ ∃ log : A.points →+ (Fin 1 → L), A.normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
        log (e (ellipticCM algebraicI algebraicI_sq x)) 0 =
          algebraMap Ω L algebraicI * log (e x) 0 := by
  intro C
  have hz : C.evalK A.origin C.he 0 = 0 := by
    have h := (val 0 hu).trans (c.parameter ((extendedPoints E).symm 0)).symm
    rw [map_zero, map_zero] at h
    exact h
  have ha : Lie.augmentation A.variety A.origin (C.germ 0) = 0 :=
    (stoll_augmentation_section (A := A.variety) (e := A.origin) U hu t).trans hz
  have hw : (cubicYChart A U hu w).germ 0 =
      C.germ 0 ^ 3 - C.germ 0 * (cubicYChart A U hu w).germ 0 ^ 2 := by
    have h := congrArg (A.variety.left.presheaf.germ U (pointSupport A.variety A.origin) hu) curve
    rw [map_sub, map_mul, map_pow, map_pow] at h
    exact h
  have good := cubic_parameter_good A C dim _ gen hw hz ha
  obtain ⟨log,hn,_⟩ := A.exists_unique_normalizedLog (L := L) p C good
  exact ⟨good,log,hn,positive_counter_point E c C good val p log hn⟩

#print axioms cubic_y_positive
end
end Q484.Unnumbered

