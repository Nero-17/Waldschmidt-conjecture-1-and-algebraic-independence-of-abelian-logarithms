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


theorem cubic_y_positive
    (U : (powerBaseObject E).variety.left.Opens) (hu : pointSupport (powerBaseObject E).variety (powerBaseObject E).origin ∈ U)
    (t w : Γ((powerBaseObject E).variety.left,U))
    (dim : Module.finrank Ω (lieSpace (powerBaseObject E).variety (powerBaseObject E).origin) = 1)
    (val : ∀ (x : (powerBaseObject E).points) (hx : pointSupport (powerBaseObject E).variety x.toMul ∈ U),
      let P := c.rep Ω ((extendedPoints E).symm x)
      sectionValue U t x.toMul.left hx = -P.val 0 / P.val 1)
    (curve : w = t ^ 3 - t * w ^ 2)
    (gen : ∀ a : Lie.localRing (powerBaseObject E).variety (powerBaseObject E).origin,
      ∃ (b : Ω) (r s : Lie.localRing (powerBaseObject E).variety (powerBaseObject E).origin),
        a = Lie.constants (powerBaseObject E).variety (powerBaseObject E).origin b + r * (cubicYChart (powerBaseObject E) U hu t).germ 0 +
          s * (cubicYChart (powerBaseObject E) U hu w).germ 0)
    (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra Ω L] [NormedAlgebra ℚ_[p] L] :
    let C := cubicYChart (powerBaseObject E) U hu t
    (powerBaseObject E).goodParameters C ∧ ∃ log : (powerBaseObject E).points →+ (Fin 1 → L), (powerBaseObject E).normalizedLog p C log ∧
      ∀ (r : Ω) (hr : r^2 = 5),
        let x := counterTwist r hr counterP
        let e := (c.coordinates.t Ω).symm.trans (extendedPoints E)
        log (e (ellipticCM algebraicI algebraicI_sq x)) 0 =
          algebraMap Ω L algebraicI * log (e x) 0 := by
  intro C
  have hz : C.evalK (powerBaseObject E).origin C.he 0 = 0 := by
    have h := (val 0 hu).trans (c.parameter ((extendedPoints E).symm 0)).symm
    refine h.trans ?_
    rw [map_zero, map_zero]
    rfl
  have ha : Lie.augmentation (powerBaseObject E).variety (powerBaseObject E).origin (C.germ 0) = 0 :=
    (stoll_augmentation_section (A := (powerBaseObject E).variety) (e := (powerBaseObject E).origin) U hu t).trans hz
  have hw : (cubicYChart (powerBaseObject E) U hu w).germ 0 =
      C.germ 0 ^ 3 - C.germ 0 * (cubicYChart (powerBaseObject E) U hu w).germ 0 ^ 2 := by
    have h := congrArg ((powerBaseObject E).variety.left.presheaf.germ U (pointSupport (powerBaseObject E).variety (powerBaseObject E).origin) hu) curve
    rw [map_sub, map_mul, map_pow, map_pow] at h
    exact h
  have good := cubic_parameter_good (powerBaseObject E) C dim _ gen hw hz ha
  obtain ⟨log,hn,_⟩ := (powerBaseObject E).exists_unique_normalizedLog (L := L) p C good
  exact ⟨good,log,hn,positive_counter_point E c C good val p log hn⟩

#print axioms cubic_y_positive
end
end Q484.Unnumbered

