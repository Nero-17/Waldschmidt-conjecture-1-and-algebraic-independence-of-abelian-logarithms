import Q484.HeightFull.ChosenSignedFourActualScaled
import Q484.HeightFull.ChosenSampledOrbit
import Q484.HeightFull.ChosenTransportMatrix
namespace Q484.HeightFull
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.Crystal
open scoped Classical
set_option maxHeartbeats 4200000
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem rank61Uniform
    (row col : J → I) (r : ℕ) (hr : 0 < r)
    (ω ε₀ : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hU : U.det ≠ 0) (p : MvPolynomial (MarkParam I J) ℚ)
    (a : MarkIndex I J → ℤ) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    (D : ℕ) {d b : ℕ} (hb : 0 < b) (ix : Fin d ≃ Col I J)
    (c : (Fin (2*r) → Col I J) → ℚ) (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ) (growth : Tendsto (fun t => stageSize (Fintype.card (MarkWord I J (2*r))) (level b (Fintype.card (MarkWord I J (2*r)) ) (j t)) (j t)) atTop atTop)
    (prev : ∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ ((2^((stageSize (Fintype.card (MarkWord I J (2*r))) (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t))^4) : ℕ) : ℤ))
    (stable : RankStopStable row col ε₀ r (markNormalized row col ε₀ 1 U v z 0 0) (cutoff b) j (level b (Fintype.card (MarkWord I J (2*r)))) )
    (stop : ∀ᶠ t in atTop, markStopped r (Fintype.card (MarkWord I J (2*r))) (markNormalized row col ε₀ 1 U v z 0 0) (cutoff b t) (level b (Fintype.card (MarkWord I J (2*r)))) (j t))
    (sample : ∀ᶠ t in atTop, seq t = sampledIndex (stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0)) (cutoff b t) (stageError (Fintype.card (MarkWord I J (2*r))) (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (j t)) (scaledPool b j) (q t) ∧ ConditionedAt (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0)) (stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0)) (cutoff b t) (stageError (Fintype.card (MarkWord I J (2*r))) (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (j t)) (scaledPool b j) prime (2*r) (stageSize (Fintype.card (MarkWord I J (2*r))) (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (q t))
    : ∀ᶠ t in atTop, let N := seq t ^ (2*r); ∀ [NeZero N] (hq : q t ∣ N) (hd : ∀ l : ↥(scaledPool b j t), l.val ∣ N)
      (B : ∀ l : ↥(scaledPool b j t), Submodule (ZMod l.val) (MarkWord I J (2*r) → ZMod l.val)),
      (∀ l, IsCompl (reducedEquationLattice l.val (stageForms (symmetryForms (Col I J) (2*r)) (pureCoordinates (2*r) (markNormalized row col ε₀ 1 U v z 0 0)) (cutoff b t) (stageError (Fintype.card (MarkWord I J (2*r))) (level b (Fintype.card (MarkWord I J (2*r))) (j t)) (j t)) (j t))) (B l)) →
      ∀ L : ℕ, L ≤ (seq t)^D → ∀ {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
      (hΩ : ∀ w : ℂ × ℂ, U *ᵥ periodPair w = periodPair (U.det • Ω.symm w)) (x : MarkParam I J → Fin L)
      (n₀ : ℂ) (hn₀ : n₀ ≠ 0) (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ),
      Four (relabelGroup g (samplingSubgroup (fun _ : Fin (2*r) => (Col.scalar : Col I J)) (scaledPool b j t) hq hd B))
        (Q484.Scales.degree b t (j t):ℝ) ((2:ℝ)^Q484.Scales.count b t (j t)) (seq t)
          (globalFullTransform (fun _ : Fin (2*r) => ω • ((markedIncrementMatrix row col (fullPoint a (some x)) n₀ hn₀ Ω U hU).submatrix ix ix).transpose)
            (fun w => σ (eval (fun i => gridNode K (x i)) (coefficients row col r p a K (ix ∘ w))))) := by
  intro t N hq hd B hB L hL K _ _ σ Ω hΩ x n₀ hn₀ g
  exact stage_four_signed_actual_scaled ω ε₀ r hr row col U v z hU p a Φ ha read D hb ix c hc j seq q prime growth
    (by filter_upwards [prev] with t h i hi; exact ⟨h i hi, by omega⟩) stable stop sample N hq hd B hB L hL σ Ω hΩ x n₀ hn₀ g
#print axioms rank61Uniform
end Q484.HeightFull



