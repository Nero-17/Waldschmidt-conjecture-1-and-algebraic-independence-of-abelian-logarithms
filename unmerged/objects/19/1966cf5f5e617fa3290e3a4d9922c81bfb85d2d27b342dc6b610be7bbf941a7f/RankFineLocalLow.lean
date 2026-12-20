import Q484.HeightFull.RankFineLocal
import Q484.HeightFull.RankFineLimitTorsion
namespace Q484.Height
open Filter Topology
variable (p : ℕ) [Fact p.Prime] {I X T G : Type} [Fintype I] [DecidableEq I]
  [AddCommGroup X] [AddCommGroup G] [AddCommGroup T] [Module ℤ_[p] T]
  [TopologicalSpace X] [IsTopologicalAddGroup X] [CompactSpace X] [T2Space X]

variable [Finite T] [TotallySeparatedSpace X]

theorem rankFineLocalLow [Subsingleton I]
    (P : I → G) (actualPoint : G →+ X)
    (e : ℚ_[p] → X) (localLog : X →+ ℚ_[p]) (hc : Continuous localLog)
    (he : Filter.map e (𝓝 0) = 𝓝 0) (hl : ∀ᶠ u in 𝓝 0, localLog (e u) = u)
    (j : T →+ X) (hj : Function.Injective j) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (inj : Function.Injective actualPoint) (free : LinearIndependent ℤ P) :
    let φ := rankFineLocal p P actualPoint j primary
    let J := rankFineMap p I T
    LinearMap.ker φ = ⊥ ∧ ∀ (B : LinearMap.BilinForm ℚ_[p] (I → ℚ_[p]))
      (e : Empty → LinearMap.ker φ), (Matrix.of fun i k => B (J (e i).val) (J (e k).val)).det = 1 := by
  obtain ⟨H,_,hH,chart⟩ := rankFineOpen e localLog he hl
  exact rankFineActualLow P actualPoint H hH.index_ne_zero localLog chart j hj primary
    (rankFineLimitMap p X) (rankFineLimitContinuous p X) (rankFineLimitSurjective p X).denseRange
    (rankFineLimitProj p X) (rankFineLimitLinear p X localLog hc)
    (rankFineLimitLinear_apply p X localLog hc)
    (rankFineLogNonzero H hH.index_ne_zero localLog chart actualPoint inj P free)

#print axioms rankFineLocalLow
end Q484.Height
