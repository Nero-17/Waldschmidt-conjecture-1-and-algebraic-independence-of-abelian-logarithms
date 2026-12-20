import Q484.SignedFull.SingleStageStopped24
import Q484.SignedFull.SingleSelectedDistance24
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Matrix Q484.CompareFull Q484.Upper Q484.NodeVary Q484.Main Q484.MovingCompare Q484.QuantTheta Q484.Tensor Q484.Smooth
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
theorem singleStageDistance24 {I J : Type} [Finite I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    [Fintype (SingleCol I J)] [DecidableEq (SingleCol I J)]
    {r d L m j : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (p : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) (ω : ℂ)
    (h : (Fin (2*r) → SingleCol I J) → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (hc : 1 ≤ H j) (hp : 0 < ε j)
    (c : (Fin (2*r) → Col I J) → ℚ) :
    let idx := Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e
    let F := stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) H ε j
    let W := equationSpace ℚ (stageForms (symmetryForms (SingleCol I J) (2*r)) h H ε j)
    let V := W ⊓ LinearMap.ker ((rationalFunctional ℚ c).comp (diagonalTensor ℚ (2*r)))
    equationSpace ℚ (stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) H ε (j+1)) = equationSpace ℚ F →
    equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) < equationSpace ℚ F →
    (∀ (T : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
      (∀ w ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c),
        (fun u => w (selectCol ∘ e ∘ u)) ∈ T) →
      ∀ y : MarkParam I J → Fin L, ∀ direction : (Fin (2*r) → Fin d) → ℂ,
        U.det^(2*r) • direction = gridTensor row col r U p a (some y) ∘ (fun u => selectCol ∘ e ∘ u) →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ (Fin (2*r) → Fin d))
          (complexSpace T : Set _) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    V < W ∧
      Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • (fun u : Fin (2*r) → Fin d =>
        tensorAction (2*r) (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)
          (fun w => σ (MvPolynomial.eval (fun t => gridNode K (x t)) (coefficients row col r p a K w)))
          (selectCol ∘ e ∘ u))))
        (complexSpace (pull idx V) : Set (EuclideanSpace ℂ (Fin (2*r) → Fin d))) ≤
        (2:ℝ)^(-((m:ℝ)^4)) := by
  intro idx F W V stop drop dist
  have red := singleStageStopped24 (h:=h) (H:=H) (ε:=ε) hc hp (rationalFunctional ℚ c) stop drop
  refine ⟨red.1,dist (pull idx V) ?_ x _ (selected_grid_tensor24 e row col p a σ U n hn Ω hτ hU x)⟩
  intro w hw
  change (selectTensor ℚ (2*r) w ∘ idx) ∘ idx.symm ∈ V
  rw [show (selectTensor ℚ (2*r) w ∘ idx) ∘ idx.symm = selectTensor ℚ (2*r) w by funext t; simp]
  exact red.2 w hw

#print axioms singleStageDistance24
end Q484.HeightGrid

