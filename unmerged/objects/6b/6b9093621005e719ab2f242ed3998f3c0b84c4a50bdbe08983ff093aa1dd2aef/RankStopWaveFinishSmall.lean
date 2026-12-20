import Q484.HeightFull.RankStopSectionZSmall
import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankStandardTopologyCompact
import Q484.HeightFull.RankStandardTopologyGroup
import Q484.HeightFull.RankStandardTopology
namespace Q484.Height
open scoped Classical
local instance waveSmallPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankStopWaveFinishSmall (D : WeierstrassCurve.Affine ℤ)
    [top : ∀ w, TopologicalSpace (bernardiFibre D w)]
    (topology : ∀ w, top w = rankProjectiveTopology D w)
    (hW : D.Δ ≠ 0) (addition : rankAdditionSource) (p : Nat.Primes) :
    ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, k ∣ m →
    ∀ {I : Type} [LinearOrder I] (P : I → (D.map (Int.castRingHom ℚ)).Point),
    (∀ i, m • P i ≠ 0) →
    let z₀ := rankStopSectionZ D (fun i => m • P i)
    (∀ i, ‖(z₀ i : ℚ_[p.val])‖ ≤ ((p.val:ℝ)^25)⁻¹) ∧ (∀ i, z₀ i ≠ 0) := by
  have he : top = rankProjectiveTopology D := funext topology
  subst top
  letI : ∀ w, TopologicalSpace (bernardiFibre D w) := rankProjectiveTopology D
  letI : ∀ w, IsTopologicalAddGroup (bernardiFibre D w) :=
    fun w => rankStandardTopologyGroup D w rfl (addition D w hW)
  letI : ∀ w, CompactSpace (bernardiFibre D w) := fun w => rankStandardTopologyCompact D w hW
  letI : ∀ w, TotallySeparatedSpace (bernardiFibre D w) := fun w => rankStandardTopology D w rfl
  exact rankStopSectionZSmall D (fun _ => rfl) p

#print axioms rankStopWaveFinishSmall
end Q484.Height
