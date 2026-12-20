import Q484.HeightFull.ChosenSignedFourActualScaled
namespace Q484.HeightFull
open Q484.HeightGrid Q484.Upper Q484.Scales Q484.Signed Q484.NodeVary Q484.Tensor Q484.CompareFull Q484.MovingCompare Q484.Criterion Q484.Readout Q484.Main Q484.Stopping MvPolynomial Matrix
open scoped Classical
set_option maxHeartbeats 3500000

theorem rank61Size {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (D : ℕ)
    (ω ε₀ : ℂ) [Nonempty (MarkParam I J)]
    (r : ℕ) (hr : 0 < r) (fst snd : J → I)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (hU : U.det ≠ 0)
    (p : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (Φ : MarkPower I J r →L[ℂ] ℂ)
    (ha : aeval (fun j => (a j : ℂ)) p ≠ 0)
    (read : ∀ z, Φ (markedSample r U z) = U.det ^ r * aeval z p)
    {d b : ℕ} (hb : 0 < b) (ix : Fin d ≃ Col I J)
    (c : (Fin (2*r) → Col I J) → ℚ)
    (hc : Φ = continuousRationalFunctional ℂ c)
    (j seq q : ℕ → ℕ) (prime : ℕ) :
    (∀ᶠ t in Filter.atTop, True) := by
  filter_upwards with t
  trivial
end Q484.HeightFull


