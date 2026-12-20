import Q484.HeightFull.MarkedOrbitLocalPoints
import Q484.HeightFull.MarkedOrbitLocalDen
import Q484.HeightFull.MarkedOrbitLocalS
import Q484.HeightFull.MarkedOrbitPointCast
import Q484.HeightFull.ChosenPointSum
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries
open scoped Classical
variable {I : Type} [LinearOrder I] (p : ℕ) [Fact p.Prime] (B : WeierstrassCurve.Affine ℤ)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
variable [(M).IsElliptic] [(E).IsElliptic]
set_option maxHeartbeats 1800000
theorem markedOrbitLocalRational (W T : PowerSeries ℚ_[p])
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (P : I → (M).toAffine.Point) (free : LinearIndependent ℤ P)
    (q : (M).toAffine.Point → ℚ_[p])
    (deep : ∀ i, ‖q (P i)‖ ≤ ((p:ℝ)^10)⁻¹)
    (lift : ∀ i, markedOrbitPointCast p B (P i) = longGroupPoint E W T (q (P i))) :
    let s := markedOrbitS M
    let d := fun x : (M).toAffine.Point => (Nat.sqrt (bernardiX x).den : ℚ)
    (∀ i, (s (P i) : ℚ_[p]) = -2 * longShortX E W T (q (P i)) / longShortY E W T (q (P i))) ∧
    let σ := fun z => z * hValue (sigmaSeries (longX W⁻¹ T E.b₂)) z
    let t := fun x => longL E W T (q x) - 1 / (-2 * longShortX E W T (q x) / longShortY E W T (q x))
    ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS P s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio P d j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) ≠ 0) ∧
      (∀ j, orbitΘ P q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq P q t j‖ ≤ twistRadius p) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p]) / orbitΘ P q σ j‖ = 1) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) * ((D j : ℚ) : ℚ_[p]) =
        ((orbitSmallS P s j * orbitDRatio P d j : ℚ) : ℚ_[p])) := by
  intro s d
  have h1 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₁
  have h2 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₂
  have h3 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₃
  have h4 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₄
  have h6 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₆
  refine markedOrbitLocalPoints p E W T h1 h2 h3 h4 h6 hw hflow P s d q
    (markedOrbitPointCast p B) (markedOrbitPointCast_injective p B)
    free.ne_zero (fun i j => (chosenPointSum free i j).2.2) deep lift ?_
  intro x z he hz hn
  obtain ⟨hx,hy⟩ := markedOrbitPointCast_coords p B W T hw hflow x z hz hn he
  have hE : E = (M).map (algebraMap ℚ ℚ_[p]) := by
    ext <;> simp
  have hs := markedOrbitLocalS p M x E hE W T h1 h2 h3 h4 h6 hw hflow z hz hn hx hy
  exact ⟨hs.2.1, hs.1, markedOrbitLocalDen p E W T h1 h2 h3 h4 h6 hw hflow z hz hn B x hx hy⟩
#print axioms markedOrbitLocalRational
end Q484.HeightFull
