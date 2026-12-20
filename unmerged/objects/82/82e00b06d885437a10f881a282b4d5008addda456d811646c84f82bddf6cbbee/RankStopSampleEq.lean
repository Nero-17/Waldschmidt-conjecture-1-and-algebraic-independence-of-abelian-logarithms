import Q484.HeightComplex.FactorModeTwist
import Q484.HeightFull.RankStopTwistZero

namespace Q484.Height.ComplexFactor
open Q484.Crystal MarkedProjection
theorem rankStopSampleEq {d : ℕ} {I : Type} [LinearOrder I]
    (idx : Fin d ≃ Col I (PairIndex I)) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ) (u : ℂ) :
    ∀ j, stopped idx.symm Ω b γ u j =
      markNormalized (fun p : PairIndex I => p.val.1) (fun p => p.val.2) 1 1 Ω.adjugate
        (fun i => (twistV Ω b i 0, twistV Ω b i 1)) (-γ + 0) 0 0 (idx j) := by
  intro j
  exact congrFun (rankStopTwistZero (fun p : PairIndex I => p.val.1)
    (fun p => p.val.2) u Ω b γ) (idx j)

#print axioms rankStopSampleEq
end Q484.Height.ComplexFactor
