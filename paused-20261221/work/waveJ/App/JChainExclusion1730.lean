import JActualAppChainObstruction
import JAppRho
namespace Q484.Spectral
open Q484.Unnumbered20 Real Q484.Tensor Q484.OneEquation Q484.Perimeter Filter Topology
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

theorem chainExclusion1730 (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    (U ratio gap : ℕ → ℝ) (C : ℝ) (hu : Tendsto U atTop atTop)
    (hr : Tendsto (fun i => ratio i * U i ^ 101) atTop (𝓝 0))
    (hg : Tendsto gap atTop atTop) :
    ∀ᶠ i in atTop, ∀
    {S J T : Type} [Fintype S] [Nontrivial S] [Fintype J] [Fintype T]
    (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (inc : S ↪ T) (y : T → ℝ × ℝ) (hy : ∀ j, y (inc j) = p j)
    (Z G : (∀ j, D j) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (M err t γ : ℝ) (hq : 0 < q) (hM : 0 ≤ M)
    (hγ : γ ∈ Set.Icc (0 : ℝ) (1/2))
    (tree : TreeSpan y Set.univ (1+2*γ))
    (main : geodesicCostBound p D (fun z => (Z z : ℂ)) M),
    let Y := originalIndicator support B D read
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    let w := ∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)
    let A := siteDiameter p * (log (Fintype.card (∀ j, D j)) / log 2)
    ρ = ratio i → A ≤ C * U i ^ 101 → M ≤ w-t*γ/2+err → gap i ≤ t*γ/2-err → False := by
  have small : Tendsto (fun i => C * (ratio i * U i ^ 101)) atTop (𝓝 0) := by
    simpa using hr.const_mul C
  filter_upwards [Q484.Crystal.NeroFirstCopy.chain_rho_eventually_le_two_thirds ratio U hu hr,
    small.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1)),
    hg.eventually (eventually_gt_atTop 5)] with i hρ hsml hgap
  intro S J T _ _ _ _ support B _ hb hs D _ read p hp inc y hy Z G b q hZ hG M err t γ hq hM hγ tree main
  intro Y ρ w A heq hA hcost hlow
  have hn : 0 ≤ ρ := by
    unfold ρ
    refine add_nonneg (div_nonneg (log_nonneg ?_) (by positivity)) (by positivity)
    apply le_add_of_nonneg_right
    unfold frob
    positivity
  have hprod : ρ * A ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hA hn).trans ?_
    rw [heq, mul_left_comm]
    exact hsml.le
  have h := actualChainObstruction29 extension comparison boundary support B hb hs D read p hp
    inc y hy Z G b q hZ hG M err t γ hq hM hγ tree main (heq.trans_le hρ) hprod hcost
  exact (not_lt_of_ge (hlow.trans h)) hgap

#print axioms chainExclusion1730
end Q484.Spectral
