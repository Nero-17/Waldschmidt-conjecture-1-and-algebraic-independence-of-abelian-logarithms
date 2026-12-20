import Q484.HeightFull.RankStandardSource
import Q484.HeightFull.RankFineLocalLow
import Q484.Height.BernardiActualPoint

namespace Q484.Height
open Filter Topology
open scoped Classical
local instance rankFineLowPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

theorem rankFineExternalLow (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) (addition : rankAdditionSource)
    {I T : Type} [Fintype I] [DecidableEq I] [Subsingleton I]
    [AddCommGroup T] [Module ℤ_[p.val] T] [Finite T]
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P)
    (j : T →+ bernardiFibre W p) (hj : Function.Injective j)
    (primary : ∀ t : T, ∃ b : ℕ, p.val ^ b • t = 0) :
    letI top := rankProjectiveTopology W p
    letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
    letI compact := rankStandardTopologyCompact W p hW
    letI sep := rankStandardTopology W p rfl
    ∀ (e : ℚ_[p.val] → bernardiFibre W p) (L : bernardiFibre W p →+ ℚ_[p.val]),
      Continuous L → Filter.map e (𝓝 0) = 𝓝 0 → (∀ᶠ u in 𝓝 0, L (e u) = u) →
      let φ := rankFineLocal p.val P (bernardiActualPoint W p.val) j primary
      let J := rankFineMap p.val I T
      Function.Injective (bernardiActualPoint W p.val) ∧ LinearMap.ker φ = ⊥ ∧
      ∀ (B : LinearMap.BilinForm ℚ_[p.val] (I → ℚ_[p.val]))
        (v : Empty → LinearMap.ker φ), (Matrix.of fun i k => B (J (v i).val) (J (v k).val)).det = 1 := by
  letI top := rankProjectiveTopology W p
  letI grp := rankStandardTopologyGroup W p rfl (addition W p hW)
  letI compact := rankStandardTopologyCompact W p hW
  letI sep := rankStandardTopology W p rfl
  intro e L hc he hl
  have inj := bernardiActualPoint_injective W p.val
  exact ⟨inj, rankFineLocalLow p.val P (bernardiActualPoint W p.val) e L hc he hl
    j hj primary inj free⟩

#print axioms rankFineExternalLow
end Q484.Height


