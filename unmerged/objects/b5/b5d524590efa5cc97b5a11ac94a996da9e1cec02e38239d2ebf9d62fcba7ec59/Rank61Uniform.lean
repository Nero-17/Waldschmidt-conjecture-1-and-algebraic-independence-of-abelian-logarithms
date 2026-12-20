import Q484.HeightFull.ChosenSignedFourActualScaled
import Q484.HeightFull.ChosenSampledOrbit
import Q484.HeightFull.ChosenTransportMatrix
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.Crystal
open scoped Classical
set_option maxHeartbeats 4200000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)] [Nonempty (MarkParam I J)]
theorem rank61Uniform
    (row col : J → I) (r : ℕ) (hr : 0 < r)
    (ω ε₀ : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hU : U.det ≠ 0) (p : MvPolynomial (MarkParam I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {d b : ℕ} (hb : 0 < b) (ix : Fin d ≃ Col I J)
    (c : (Fin (2*r) → Col I J) → ℚ) (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ)
    (growth : Tendsto (fun t => stageSize (Fintype.card (MarkWord I J (2*r)))
      (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) atTop atTop)
    (prev : ∀ᶠ t in atTop, ∀ i < j t,
      cutoff b t i ≤ ((2^((stageSize (Fintype.card (MarkWord I J (2*r)))
        (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t))^4) : ℕ) : ℤ))
    (stable : RankStopStable row col ε₀ r
      (markNormalized row col ε₀ 1 U v z 0 0) (cutoff b) j
      (level b (Fintype.card (MarkWord I J (2*r)))))
    (stop : ∀ᶠ t in atTop, markStopped r (Fintype.card (MarkWord I J (2*r)))
      (markNormalized row col ε₀ 1 U v z 0 0) (cutoff b t)
      (level b (Fintype.card (MarkWord I J (2*r)))) (j t))
    (sample : ∀ᶠ t in atTop, seq t = sampledIndex
      (stageForms (symmetryForms (Col I J) (2*r))
        (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0))
        (cutoff b t) (stageError (Fintype.card (MarkWord I J (2*r)))
          (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (j t))
      (scaledPool b j) (q t) ∧ ConditionedAt
      (fun _ : Fin (2*r) => (Col.scalar : Col I J))
      (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0))
      (stageForms (symmetryForms (Col I J) (2*r))
        (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0))
        (cutoff b t) (stageError (Fintype.card (MarkWord I J (2*r)))
          (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (j t))
      (scaledPool b j) prime (2*r)
      (stageSize (Fintype.card (MarkWord I J (2*r)))
        (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (q t)) :
    stage_four_signed_actual_scaled ω ε₀ r hr row col U v z hU p a Φ ha read D hb ix c hc j seq q prime growth
      (by filter_upwards [prev] with t h i hi; exact ⟨h i hi, by omega⟩)
      stable stop sample := by
  exact stage_four_signed_actual_scaled ω ε₀ r hr row col U v z hU p a Φ ha read D hb ix c hc j seq q prime growth
    (by filter_upwards [prev] with t h i hi; exact ⟨h i hi, by omega⟩) stable stop sample
#print axioms rank61Uniform
end Q484.HeightFull
