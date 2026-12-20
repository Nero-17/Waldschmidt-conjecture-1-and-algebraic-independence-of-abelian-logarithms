import Q484.SignedFull.RightSampleSite
import Q484.SignedFull.RightFullReceive
namespace Q484.HeightGrid
open Q484.Crystal Q484.Criterion Q484.Readout Q484.Tensor MvPolynomial
open Q484.Smooth Q484.Spectral Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
variable {I J V X F W Y : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] (r : ℕ)
    (row col : J → I) (scale : ℕ) (idx : V → Option (MarkIndex I J))
    {m s : ℕ} {Ξ : Type}

theorem right_corrected_site {K : Type} [NormedField K] (σ : F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (x : MarkParam I J → K) (op : Ξ → Matrix X X (MvPolynomial V F))
    (source : Ξ → Matrix X X F) (corr : Matrix X X F) (lift : Ξ → Matrix X X F)
    {A D δ : ℝ} (hA : 0 ≤ A) (hd : 0 ≤ δ)
    (hc : ∀ i j, ‖σ (corr i j)‖ ≤ A)
    (hl : ∀ z i j, ‖σ (lift z i j)‖ ≤ A*D)
    (hop : ∀ z i j, localPair D δ (σ (source z i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale idx (op z i j)))))
    (z : Ξ) (i j : X) :
    let raw := op z * corr.map (C : F →+* MvPolynomial V F) + (lift z).map C
    localPair (A*D) (A*δ) (σ ((source z * corr + lift z) i j))
      (eval x (MvPolynomial.map σ (chartSubstitution row col scale idx (raw i j)))) := by
  intro raw
  have h := stationSum ultra Finset.univ (fun k => σ (corr k j)) (fun k => σ (source z i k))
    (fun k => MvPolynomial.map σ (chartSubstitution row col scale idx (op z i k)))
    (σ (lift z i j)) x (D := D) hA hd (fun k _ => hc k j) (hl z i j) (fun k _ => hop z i k)
  have hC (a : F) : algebraMap F (MvPolynomial (MarkParam I J) F) a = C a := rfl
  simp only [raw, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,chartSubstitution,
    map_add, map_sum, map_mul, aeval_C, hC, MvPolynomial.map_C, eval_C] at h ⊢
  simpa only [add_comm, mul_comm, map_add, map_sum, map_mul, eval_C] using h

#print axioms right_corrected_site
end Q484.HeightGrid

