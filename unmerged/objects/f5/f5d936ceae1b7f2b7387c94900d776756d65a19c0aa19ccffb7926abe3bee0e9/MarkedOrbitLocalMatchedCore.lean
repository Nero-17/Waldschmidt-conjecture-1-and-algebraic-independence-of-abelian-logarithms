import Q484.HeightFull.MarkedOrbitLocalAligned
import Q484.HeightFull.MarkedOrbitChiNear
import Q484.HeightFull.MarkedOrbitSigma
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance matchedPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 2600000
theorem markedOrbitLocalMatchedCore (hB : B.Δ ≠ 0)
    [top : ∀ w, TopologicalSpace (bernardiFibre B w)]
    [IsTopologicalAddGroup (bernardiFibre B p)] [CompactSpace (bernardiFibre B p)]
    [T2Space (bernardiFibre B p)] [TotallyDisconnectedSpace (bernardiFibre B p)]
    (topology : ∀ w, top w = rankProjectiveTopology B w)
    {R₀ : PowerSeries ℚ} (chart : SigmaFormalChart (bernardiCurve B) R₀)
    (q : (M).toAffine.Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint B p.val) (𝓝 0),
      q A = bernardiActualLog B p.val chart (bernardiActualPoint B p.val A))
    {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point)
    (free : LinearIndependent ℤ R)
    (chartEval : ∀ (U T : PowerSeries ℚ_[p.val]), LongWEquation E U →
      derivative (X*T) = PowerSeries.subst (X*T) (longField E U) →
      let short := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀ + C ((B.b₂ : ℚ_[p.val])/12)
      longX U⁻¹ T (E).b₂ = 1 + X^2 * short ∧
      ∀ z : ℚ_[p.val], ‖z‖ ≤ ((p.val:ℝ)^6)⁻¹ → z ≠ 0 → bernardiSum short z ≠ 0 →
      (∑' n : ℕ, coeff n (derivative (bernardiSeries short)) * z^n) / bernardiSum short z =
        longL E U T z) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → k ∣ n →
    let P := fun i => n • R i
    let s := markedOrbitS M
    let d := fun x : (M).toAffine.Point => (Nat.sqrt (bernardiX x).den : ℚ)
    let r := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R₀
    let σ := bernardiSum (r + C ((B.b₂ : ℚ_[p.val])/12))
    let t := fun x => cmZeta ((bernardiCurve B).map (algebraMap ℚ ℚ_[p.val])) r (q x) - 1 / (s x : ℚ_[p.val])
    ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS P s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio P d j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) ≠ 0) ∧
      (∀ j, orbitΘ P q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq P q t j‖ ≤ twistRadius p.val) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p.val]) / orbitΘ P q σ j‖ = 1) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p.val]) * ((D j : ℚ) : ℚ_[p.val]) =
        ((orbitSmallS P s j * orbitDRatio P d j : ℚ) : ℚ_[p.val])) := by
  haveI : (E).IsElliptic := by
    constructor
    simp only [WeierstrassCurve.map_Δ, Int.coe_castRingHom, isUnit_iff_ne_zero]
    exact_mod_cast hB
  obtain ⟨W,T,hw,hflow,m,hm,log,_,same,_,law,_,run⟩ :=
    markedOrbitLocalAligned p.val B chart q eq
  obtain ⟨k,hk,near⟩ := markedOrbitChiNear B p topology chart q eq
  refine ⟨m*k,Nat.mul_pos hm hk,?_⟩
  intro n hn hd P s d r σ t
  have hmn := dvd_trans (dvd_mul_right m k) hd
  have hkn := dvd_trans (dvd_mul_left k m) hd
  obtain ⟨hs,S,D,hS,hD,hsq,hΘ,small,normUnit,hcast⟩ := run R free n hn hmn
  obtain ⟨hX,hZ⟩ := chartEval W T hw hflow
  have hσ : σ = fun z => z * hValue (sigmaSeries (longX W⁻¹ T (E).b₂)) z :=
    funext (markedOrbitSigma hX)
  rw [hσ]
  refine ⟨S,D,hS,hD,hsq,hΘ,?_,normUnit,hcast⟩
  have he (i : I) : t (P i) = longL E W T (q (P i)) -
      1 / (-2 * longShortX E W T (q (P i)) / longShortY E W T (q (P i))) := by
    obtain ⟨nz,hv,chi⟩ := near n hkn (R i) (cm_point_free free i n hn)
    have hq : ‖q (P i)‖ ≤ ((p.val:ℝ)^6)⁻¹ := by
      rw [← same, AddMonoidHom.comp_apply]
      unfold P
      rw [map_nsmul]
      have h₁ : 1 ≤ (p.val:ℝ) := by exact_mod_cast p.property.one_le
      exact (law _ hmn _).1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ h₁ (by decide)))
    have hz := chi.trans (hZ (q (P i)) hq nz hv)
    exact congrArg₂ (· - ·) hz (congrArg (fun u => 1 / u) (hs i))
  intro j
  unfold orbitTq
  rw [he]
  exact small j
#print axioms markedOrbitLocalMatchedCore
end Q484.HeightFull
