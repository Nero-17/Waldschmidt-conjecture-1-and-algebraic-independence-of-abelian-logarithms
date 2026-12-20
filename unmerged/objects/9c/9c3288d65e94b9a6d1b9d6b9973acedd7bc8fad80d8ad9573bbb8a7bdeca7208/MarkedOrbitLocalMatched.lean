import Q484.HeightFull.MarkedOrbitLocalMatchedCore
import Q484.HeightFull.MarkedOrbitLongX
import Q484.HeightFull.MarkedOrbitZeta
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance matchedFinalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable (B : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
local notation "E" => WeierstrassCurve.map B (Int.castRingHom ℚ_[p.val])
local notation "M" => WeierstrassCurve.map B (Int.castRingHom ℚ)
set_option maxHeartbeats 2600000
theorem markedOrbitLocalMatched (hB : B.Δ ≠ 0)
    [top : ∀ w, TopologicalSpace (bernardiFibre B w)]
    [IsTopologicalAddGroup (bernardiFibre B p)] [CompactSpace (bernardiFibre B p)]
    [T2Space (bernardiFibre B p)] [TotallyDisconnectedSpace (bernardiFibre B p)]
    (topology : ∀ w, top w = rankProjectiveTopology B w)
    {R₀ : PowerSeries ℚ} (chart : SigmaFormalChart (bernardiCurve B) R₀)
    (q : (M).toAffine.Point →+ ℚ_[p.val])
    (eq : ∀ᶠ A in comap (bernardiActualPoint B p.val) (𝓝 0),
      q A = bernardiActualLog B p.val chart (bernardiActualPoint B p.val A))
    {I : Type} [Fintype I] [LinearOrder I] (R : I → (M).toAffine.Point)
    (free : LinearIndependent ℤ R) :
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
  have h1 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₁
  have h2 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₂
  have h3 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₃
  have h4 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₄
  have h6 := IsUltrametricDist.norm_intCast_le_one ℚ_[p.val] B.a₆
  refine markedOrbitLocalMatchedCore B p hB topology chart q eq R free ?_
  intro W T hw hflow short
  have hX := markedOrbitLongX B p.val chart W T hw hflow
  exact ⟨hX,fun z hz hn hv =>
    markedOrbitZeta p.val E W T h1 h2 h3 h4 h6 hw hflow z hz hn short hX hv⟩
#print axioms markedOrbitLocalMatched
end Q484.HeightFull
