import Q484.SignedFull.SinglePullSample33
import Q484.SignedFull.SinglePullFour32
import Q484.SignedFull.SingleSamplingLower26
import Q484.HeightFull.OrbitSmallerIndex
import Q484.SignedFull.SinglePullDistance30
import Q484.SignedFull.SingleFourCount26
import Q484.SignedFull.SinglePullOriginalCount30
import Q484.SignedFull.SingleSelectedDistance24
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Matrix Q484.CompareFull Q484.Upper Q484.NodeVary Q484.Main Q484.MovingCompare Q484.QuantTheta Q484.Tensor Q484.Smooth
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
open Filter Q484.Scales Q484.Signed
theorem singlePullSameIndex34 {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

    {r d b : ℕ} (hb : 0 < b) (c : (Fin (2*r) → Col I J) → ℚ) : ∀ᶠ l : ℕ in atTop, ∀ {L m j D : ℕ} (e : Fin d ≃ SingleCol I J)
    (row col : J → I) (p : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    {K : Type} [Field K] [CharZero K] (σ : K →ₐ[ℚ] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I J → Fin L) (ω : ℂ)
    (z : SingleCol I J → ℂ)
    (ε : ℕ → ℝ) (hp : 0 < ε j),
    let h := pureCoordinates (2*r) z
    let H := cutoff b l
    let F := stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) H ε j
    equationSpace ℚ (stageForms (symmetryForms (Col I J) (2*r)) (diagonalTensor ℂ (2*r) h) H ε (j+1)) = equationSpace ℚ F →
    equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) < equationSpace ℚ F →
    (∀ (T : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
      (∀ w ∈ equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c),
        (fun u => w (selectCol ∘ e ∘ u)) ∈ T) →
      ∀ y : MarkParam I J → Fin L, ∀ direction : (Fin (2*r) → Fin d) → ℂ,
        U.det^(2*r) • direction = gridTensor row col r U p a (some y) ∘ (fun u => selectCol ∘ e ∘ u) →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ (Fin (2*r) → Fin d))
          (complexSpace T : Set _) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    2 ≤ Module.finrank ℚ (equationSpace ℚ F) →
    let forms := singlePullForms28 (2*r) F
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I J)
    ∀ (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] (q : ℕ),
    D ≤ ∏ p ∈ pool, p →
    ∀ (prime stage : ℕ), m = sampledIndex forms pool q →
    ConditionedAt scalar h forms pool prime (2*r) stage q →
    ∀ [NeZero (m^(2*r))] (hq : q ∣ m^(2*r)) (hdiv : ∀ p : ↥pool, p.val ∣ m^(2*r))
      (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin (2*r) → SingleCol I J) → ZMod p.val)),
    (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
    let S := (samplingSubgroup scalar pool hq hdiv B).map
      (permute (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e) (m^(2*r))).toAddMonoidHom
    S.index = m ∧ m = sampledIndex F pool q ∧ ∀ g : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ,
    Four (relabelGroup g S) (D:ℝ) ((2:ℝ)^Scales.count b l j) m
      ((ω^(2*r)) • (fun u : Fin (2*r) → Fin d =>
        tensorAction (2*r) (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)
          (fun w => σ (MvPolynomial.eval (fun t => gridNode K (x t)) (coefficients row col r p a K w)))
          (selectCol ∘ e ∘ u))) := by
  filter_upwards [singlePullSample33 (d:=d) hb c] with l hs
  intro L m j D e row col p a K _ _ σ U n hn Ω hτ hU x ω z ε hp h H F stop drop dist htwo
    forms scalar pool _ q hD prime stage hm sample nz hq hdiv B hcB S
  have hc : 1 ≤ H j := one_le_pow₀ (by norm_num : (1:ℤ) ≤ 2)
  have inv : ∀ y ∈ integralSolutions F, diagonalTensor ℤ (2*r) (selectTensor ℤ (2*r) y) = y := by
    intro y hy
    have hyq : (fun a => (y a : ℚ)) ∈ equationSpace ℚ F := by
      rw [equationSpace_iff]
      intro f hf
      have hfy := (integralSolutions_iff F y).mp hy f hf
      change (∑ t, (f t : ℚ) * (y t : ℚ)) = 0
      exact_mod_cast hfy
    rw [← stop] at hyq
    have hdiag := singleStageDiagonal24 (Nat.lt_succ_self j) hc hp hyq
    funext t
    have ht := congrFun hdiag t
    change (y (selectCol ∘ collapseCol ∘ t) : ℚ) = (y t : ℚ) at ht
    change y (selectCol ∘ collapseCol ∘ t) = y t
    exact_mod_cast ht
  refine ⟨?_,hm.trans (singlePullIndex28 (2*r) F inv pool q),?_⟩
  · refine (AddSubgroup.index_map_equiv _
      (permute (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) e) (m^(2*r)))).trans ?_
    obtain ⟨_,_,hsamp⟩ := sample.2.2.2.2.2.2
    clear S
    revert hq hdiv
    rw [hm]
    intro _ _
    exact (hsamp B hcB).1
  · exact hs (m:=m) (j:=j) (D:=D) e row col p a σ U n hn Ω hτ hU x ω z ε hp
      stop drop dist htwo pool q hD hq hdiv B hcB
#print axioms singlePullSameIndex34
end Q484.HeightGrid
