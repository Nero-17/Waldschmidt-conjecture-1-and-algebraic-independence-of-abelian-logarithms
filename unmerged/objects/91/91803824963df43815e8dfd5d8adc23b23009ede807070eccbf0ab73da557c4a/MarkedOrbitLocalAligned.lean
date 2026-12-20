import Q484.HeightFull.MarkedOrbitLocalComplete
import Q484.HeightFull.MarkedOrbitSlopeNear
import Q484.HeightFull.MarkedOrbitSlopeComp
import Q484.HeightFull.MarkedOrbitLocalActual
import Q484.HeightFull.MarkedOrbitLocalSlope
import Q484.HeightFull.MarkedOrbitLocalInverseSlope
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries
open scoped Classical
open Filter Topology Q484.Signed
variable (p : ℕ) [Fact p.Prime] (B : WeierstrassCurve.Affine ℤ)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 1800000
theorem markedOrbitLocalAligned [(E).IsElliptic]
    [TopologicalSpace (E).toAffine.Point] [IsTopologicalAddGroup (E).toAffine.Point]
    [CompactSpace (E).toAffine.Point] [T2Space (E).toAffine.Point]
    [TotallyDisconnectedSpace (E).toAffine.Point]
    {R₀ : PowerSeries ℚ} (chart : SigmaFormalChart (bernardiCurve B) R₀)
    (q : (M).toAffine.Point →+ ℚ_[p])
    (eq : ∀ᶠ A in comap (bernardiActualPoint B p) (𝓝 0),
      q A = bernardiActualLog B p chart (bernardiActualPoint B p A)) :
    ∃ W T : PowerSeries ℚ_[p], LongWEquation E W ∧
    derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
    ∃ m : ℕ, 0 < m ∧ ∃ log : (E).toAffine.Point →+ ℚ_[p],
    Continuous log ∧ log.comp (bernardiActualPoint B p) = q ∧
    (∀ᶠ A in comap (bernardiActualPoint B p) (𝓝 0), A ≠ 0 →
      log (bernardiActualPoint B p A) ≠ 0) ∧
    (∀ n : ℕ, m ∣ n → ∀ X₀ : (E).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint E W T (log (n • X₀))) ∧
    (∀ z : ℚ_[p], ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → log (longGroupPoint E W T z) = z) ∧
    ∀ {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point), LinearIndependent ℤ R →
    ∀ n : ℕ, 0 < n → m ∣ n →
    let P := fun i => n • R i
    let s := markedOrbitS M
    let d := fun x : (M).toAffine.Point => (Nat.sqrt (bernardiX x).den : ℚ)
    (∀ i, (s (P i) : ℚ_[p]) = -2 * longShortX E W T (q (P i)) / longShortY E W T (q (P i))) ∧
    let σ := fun z => z * hValue (sigmaSeries (longX W⁻¹ T (E).b₂)) z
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
  have h1 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₁
  have h2 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₂
  have h3 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₃
  have h4 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₄
  have h6 := IsUltrametricDist.norm_intCast_le_one ℚ_[p] B.a₆
  obtain ⟨W,T,hw,hflow,m,hm,log,hc,nz,law,inv,run⟩ := markedOrbitLocalComplete p B
  have slope := markedOrbitSlopeComp _ _
    (markedOrbitLocalSlope p E W T h1 h2 h3 h4 h6 hw hflow)
    (markedOrbitLocalInverseSlope B p chart)
  have same := markedOrbitSlopeNear p (bernardiActualPoint B p) (bernardiActualPoint_injective B p)
    log q (bernardiActualLog B p chart) eq (longGroupPoint E W T)
    (longGroupPoint_zero E W T) m hm law _ slope
    (markedOrbitLocalActual p B chart W T hw hflow)
  refine ⟨W,T,hw,hflow,m,hm,log,hc,same,nz,law,inv,?_⟩
  rw [← same]
  exact run
#print axioms markedOrbitLocalAligned
end Q484.HeightFull
