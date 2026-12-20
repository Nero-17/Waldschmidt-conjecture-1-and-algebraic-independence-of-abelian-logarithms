import Q484.HeightFull.MarkedOrbitLocalRational
import Q484.HeightFull.MarkedOrbitLocalFamily
import Q484.HeightFull.MarkedOrbitLocalLog
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries
open scoped Classical
variable (p : ℕ) [Fact p.Prime] (B : WeierstrassCurve.Affine ℤ)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 1800000
theorem markedOrbitLocalUniform [(E).IsElliptic] :
    ∃ W T : PowerSeries ℚ_[p], LongWEquation E W ∧
    derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
    ∃ m : ℕ, 0 < m ∧ ∃ log : (E).toAffine.Point →+ ℚ_[p],
    (∀ n : ℕ, m ∣ n → ∀ X₀ : (E).toAffine.Point,
      ‖log (n • X₀)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • X₀ = longGroupPoint E W T (log (n • X₀))) ∧
    ∀ {I : Type} [LinearOrder I] (P : I → (M).toAffine.Point), LinearIndependent ℤ P →
    (∀ i, ∃ Y : (M).toAffine.Point, P i = m • Y) →
    let q := log.comp (markedOrbitPointCast p B)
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
  obtain ⟨W,T,hw,hflow,m,hm,u,hu⟩ := markedOrbitLocalFamily p E h1 h2 h3 h4 h6
  obtain ⟨log,_,hl⟩ := markedOrbitLocalLog p E W T h1 h2 h3 h4 h6 hw hflow m hm u hu
  have law (n : ℕ) (hn : m ∣ n) (Y : (E).toAffine.Point) :
      ‖log (n • Y)‖ ≤ ((p:ℝ)^10)⁻¹ ∧ n • Y = longGroupPoint E W T (log (n • Y)) := by
    rw [hl n hn Y]
    exact hu n hn Y
  refine ⟨W,T,hw,hflow,m,hm,log,law,?_⟩
  intro I ord P free mul
  have step (i : I) :
      ‖log (markedOrbitPointCast p B (P i))‖ ≤ ((p:ℝ)^10)⁻¹ ∧
      markedOrbitPointCast p B (P i) = longGroupPoint E W T (log (markedOrbitPointCast p B (P i))) := by
    obtain ⟨Y,e⟩ := mul i
    rw [e,map_nsmul]
    exact law m (dvd_refl m) _
  exact markedOrbitLocalRational p B W T hw hflow P free (log.comp (markedOrbitPointCast p B))
    (fun i => (step i).1) (fun i => (step i).2)
#print axioms markedOrbitLocalUniform
end Q484.HeightFull
