import Q484.HeightFull.RankArchTorusVectorBase
import Q484.HeightFull.MarkedOrbitLocalS
import Q484.HeightDisk.LongEquation

namespace Q484.Height
open Q484.HeightFull Q484.HeightDisk Q484.HeightGrid PowerSeries
set_option maxHeartbeats 1800000
variable {F L : Type} [Field F] [CharZero F] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]

theorem rankArchTorusVectorOrbit (σ : F →+* L)
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (D : WeierstrassCurve L) (U Z : PowerSeries L)
    (hu : LongWEquation D U)
    (hZ : derivative (X*Z) = PowerSeries.subst (X*Z) (longField D U))
    (hc₄ : algebraMap ℚ_[p] L (E.c₄/12) = D.c₄/12)
    (hc₆ : algebraMap ℚ_[p] L (E.c₆/216) = D.c₆/216)
    {I : Type} [LinearOrder I] (M : WeierstrassCurve ℚ)
    (P : I → M.toAffine.Point) (q : M.toAffine.Point →+ ℚ_[p])
    (hn : ∀ i, q (P i) ≠ 0) (deep : ∀ i, ‖q (P i)‖ ≤ ((p:ℝ)^10)⁻¹)
    (hs : ∀ i, (markedOrbitS M (P i) : ℚ_[p]) =
      -2 * longShortX E W T (q (P i)) / longShortY E W T (q (P i)))
    (j : PairIndex I) (b : F) (hb : b = -(1 / (markedOrbitS M (P j.val.1) : F))) :
    let f := algebraMap ℚ_[p] L
    let t := fun a => longL E W T (q a) - 1 / (-2 * longShortX E W T (q a) / longShortY E W T (q a))
    let z := q (P j.val.1)
    orbitTq P q t j = t (P j.val.1) * q (P j.val.2) ∧
    ‖z‖ ≤ ((p:ℝ)^6)⁻¹ ∧ ‖t (P j.val.1)‖ ≤ ((p:ℝ)^6)⁻¹ ∧
      σ b = f (t (P j.val.1)) - longL D U Z (f z) := by
  have eq := longX_equation E W T hw hflow
  have hF := longX_equation_map (algebraMap ℚ_[p] L) _ _ _ D U Z hu hZ hc₄ hc₆ eq.1 eq.2
  exact ⟨rfl,rankArchTorusVectorBase p σ E W T h1 h2 h3 h4 h6 hw hflow D U Z hF _
    (hn _) (deep _) _ (hs j.val.1) b hb⟩

#print axioms rankArchTorusVectorOrbit
end Q484.Height
