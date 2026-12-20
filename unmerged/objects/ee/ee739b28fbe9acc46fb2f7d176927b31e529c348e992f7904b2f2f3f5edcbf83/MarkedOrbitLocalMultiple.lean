import Q484.HeightFull.MarkedOrbitLocalUniform
import Q484.HeightFull.MarkedOrbitLocalInverse
import Q484.HeightComplex.RankMultipleFree
import Q484.Height.BernardiActualPoint
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries
open scoped Classical
variable (p : ℕ) [Fact p.Prime] (B : WeierstrassCurve.Affine ℤ)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 1800000
theorem markedOrbitLocalMultiple [(E).IsElliptic] :
    ∃ W T : PowerSeries ℚ_[p], LongWEquation E W ∧
    derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
    ∃ m : ℕ, 0 < m ∧ ∃ log : (E).toAffine.Point →+ ℚ_[p],
    (∀ n : ℕ, m ∣ n → ∀ X₀ : (E).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint E W T (log (n • X₀))) ∧
    (∀ z : ℚ_[p], ‖z‖ ≤ ((p:ℝ)^6)⁻¹ → log (longGroupPoint E W T z) = z) ∧
    ∀ {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point), LinearIndependent ℤ R →
    ∀ n : ℕ, 0 < n → m ∣ n →
    let P := fun i => n • R i
    let q := log.comp (bernardiActualPoint B p)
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
  obtain ⟨W,T,hw,hflow,m,hm,log,law,run⟩ := markedOrbitLocalUniform p B
  refine ⟨W,T,hw,hflow,m,hm,log,law,
    markedOrbitLocalInverse p E W T h1 h2 h3 h4 h6 hw hflow log m hm (law m (dvd_refl m)),?_⟩
  intro I fin ord R free n hn hd
  apply run (fun i => n • R i) (rankMultipleFree free n hn)
  intro i
  obtain ⟨c,rfl⟩ := hd
  exact ⟨c • R i, mul_smul m c (R i)⟩
#print axioms markedOrbitLocalMultiple
end Q484.HeightFull
