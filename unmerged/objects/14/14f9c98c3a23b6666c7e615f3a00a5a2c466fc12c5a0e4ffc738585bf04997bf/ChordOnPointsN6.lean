import Q484.Unnumbered.ChordDifferenceN6
import Q484.Unnumbered20.ChordConstantN6

namespace Q484.Unnumbered
open Q484.Curve Q484.Geometry Q484.Rank WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
local notation "Ω" => AlgebraicClosure ℚ
set_option maxHeartbeats 2400000

theorem chord_on_pointsN6 [DecidableEq Ω] (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    (U : Set (powerBaseObject E).points) (hU : U.Infinite)
    (p : (powerBaseObject E).points → Fin 3 → Ω)
    (hp : ∀ u ∈ U, (descentProjective Ω).Nonsingular (p u))
    (hz : ∀ u ∈ U, p u 2 ≠ 0)
    (chord : ∀ u ∈ U, ∀ v ∈ U, v-u ≠ 0 →
      chordCleared (c.rep Ω ((extendedPoints E).symm (v-u))).val (p u) (p v)) :
    ∃ b : (descentCurve Ω).Point, ∀ u ∈ U,
      Point.toAffine (descentProjective Ω) (p u) =
        c.coordinates.t Ω ((extendedPoints E).symm u) + b := by
  refine chordConstantN6 ((extendedPoints E).symm.trans (c.coordinates.t Ω)) U hU
    (fun u => Point.toAffine (descentProjective Ω) (p u)) ?_
  intro u hu v hv hne hpos hneg
  exact chord_differenceN6 E c (v-u) (p u) (p v) (hp u hu) (hp v hv)
    (hz u hu) (hz v hv) hne hpos hneg (chord u hu v hv hne)

#print axioms chord_on_pointsN6
end Q484.Unnumbered
