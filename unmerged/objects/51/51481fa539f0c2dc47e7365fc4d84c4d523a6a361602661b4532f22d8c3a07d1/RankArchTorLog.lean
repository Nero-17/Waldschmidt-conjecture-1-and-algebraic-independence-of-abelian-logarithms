import Q484.Signed.CMReceivingField
import Q484.HeightFull.MarkedOrbitLocalAligned
import Q484.HeightFull.MarkedOrbitLongX
import Q484.HeightFull.MarkedOrbitZeta
import Q484.HeightFull.RankStandardSource
namespace Q484.Height
open Q484.HeightFull Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance torLogPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 2600000
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)

theorem rankArchTorLog (hB : B.Δ ≠ 0) (addition : rankAdditionSource)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve B) R)
    (q : (M).toAffine.Point →+ ℚ_[p.val]) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre B w) := rankProjectiveTopology B
    (∀ᶠ A in comap (bernardiActualPoint B p.val) (𝓝 0),
      q A = bernardiActualLog B p.val d (bernardiActualPoint B p.val A)) →
    ∃ W T : PowerSeries ℚ_[p.val], LongWEquation E W ∧
    derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
    longX W⁻¹ T (E).b₂ =
      1 + X^2 * (PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((B.b₂ : ℚ_[p.val])/12)) ∧
    ∃ log : (E).toAffine.Point →+ ℚ_[p.val],
      Continuous log ∧ log.comp (bernardiActualPoint B p.val) = q := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre B w) := rankProjectiveTopology B
  intro eq
  letI grp := rankStandardTopologyGroup B p rfl (addition B p hB)
  letI compact := rankStandardTopologyCompact B p hB
  letI sep := rankStandardTopology B p rfl
  haveI : (E).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hB
  obtain ⟨W,T,hw,hflow,_,_,log,hc,same,_⟩ := markedOrbitLocalAligned p.val B d q eq
  exact ⟨W,T,hw,hflow,markedOrbitLongX B p.val d W T hw hflow,log,hc,same⟩

theorem rankArchTorZeta {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve B) R)
    (W T : PowerSeries ℚ_[p.val]) (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (z : ℚ_[p.val]) (hz : ‖z‖ ≤ ((p.val:ℝ)^6)⁻¹) :
    let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
    let short := R₀ + C ((B.b₂ : ℚ_[p.val])/12)
    z ≠ 0 ∧ bernardiSum short z ≠ 0 ∧
      cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) R₀ z =
        (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * z^n) / bernardiSum short z →
    cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) R₀ z = longL E W T z := by
  intro R₀ short h
  obtain ⟨nz,hv,chi⟩ := h
  exact chi.trans (markedOrbitZeta p.val E W T
    (IsUltrametricDist.norm_intCast_le_one _ B.a₁)
    (IsUltrametricDist.norm_intCast_le_one _ B.a₂)
    (IsUltrametricDist.norm_intCast_le_one _ B.a₃)
    (IsUltrametricDist.norm_intCast_le_one _ B.a₄)
    (IsUltrametricDist.norm_intCast_le_one _ B.a₆)
    hw hflow z hz nz _ (markedOrbitLongX B p.val d W T hw hflow) hv)
#print axioms rankArchTorLog
#print axioms rankArchTorZeta
end Q484.Height
