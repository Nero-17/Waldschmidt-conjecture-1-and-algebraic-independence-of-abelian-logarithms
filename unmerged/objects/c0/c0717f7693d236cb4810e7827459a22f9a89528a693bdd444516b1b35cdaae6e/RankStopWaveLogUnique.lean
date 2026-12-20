import Q484.SignedDirection.LocalLog
import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankStandardTopologyCompact
import Q484.HeightFull.RankStandardTopologyGroup
import Q484.HeightFull.RankStandardTopology

namespace Q484.HeightFull
open Q484.Height Q484.Signed Filter Topology
open scoped Classical
local instance waveLogUniquePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankStopWaveLogUnique (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (addition : rankAdditionSource)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val]) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) →
    (∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, 0 < n → m ∣ n → ∀ A,
      q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val (n • A)) / (n : ℚ_[p.val])) ∧
    ∀ q' : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val],
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q' A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) → q' = q := by
  intro eq
  letI : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  letI : IsTopologicalAddGroup (bernardiFibre W p) :=
    rankStandardTopologyGroup W p rfl (addition W p hW)
  letI : CompactSpace (bernardiFibre W p) := rankStandardTopologyCompact W p hW
  letI : TotallySeparatedSpace (bernardiFibre W p) := rankStandardTopology W p rfl
  exact actual_log_fixed_multiple W p.val d q eq

#print axioms rankStopWaveLogUnique
end Q484.HeightFull
