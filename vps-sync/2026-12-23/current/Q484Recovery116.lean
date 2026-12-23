import Q484Recovery113
namespace Q484.Spectral
open Q484.Unnumbered20 Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem n50_recovery116_endpoints (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25)
    {r : ℕ} [Nontrivial (Fin r)] {S J : Type} [Fintype S] [Fintype J]
    (e : S ↪ Fin r) (support : J → Set S) (B : J → Type) [∀ j, Fintype (B j)]
    (hb : ∀ j, 0 < Fintype.card (B j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ j, Fintype (D j)]
    (read : ∀ j, D j ≃ (∀ k, j ∈ support k → B k))
    (p : S → ℝ × ℝ) (x : Fin r → ℝ × ℝ) (hp : ∀ j, x (e j) = p j)
    (hx : Function.Injective x)
    (Z G E : (∀ j, D j) → ℝ) (split : originalIndicator support B D read = Z + G + E) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (M A L : ℝ) (hq : 0 < q) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (budget : siteDiameter x * (log (Fintype.card (∀ j, D j)) / log 2) ≤ A)
    (main : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost (Fin r) x (fun j => j ∈ (Set.univ : Set (Fin r)) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L ∧
      f.cost S p D (fun z => (Z z : ℂ)) ≤ M) :
    let Y := originalIndicator support B D read
    let ε := frob E / frob Y
    let ρ := log (1+3*ε) / log 2 + (b : ℝ) / (b + (q : ℝ))

    ∀ θ : ℝ, ρ = θ → θ ∈ Set.Icc (0:ℝ) (2/3) →
      (∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)) ≤
      M + θ * A + L * patternEntropy θ := by
  intro Y ε ρ θ hθ h
  subst θ
  exact n50_recovery113_from_split extension comparison boundary e support B hb hs D read
    p x hp hx Z G E split b q hZ hG M A L hq hM ha hL budget main h.2

theorem n50_recovery116_scale (r R b : ℕ) (hR : 0 < R) :
    R^(r+3) / R = R^(r+2) ∧ b * (R * R^(r+2)) = b * R^(r+3) := by
  have h : R^(r+3) = R * R^(r+2) := by rw [pow_succ, mul_comm]
  rw [h,Nat.mul_div_cancel_left _ hR]
  exact ⟨rfl,rfl⟩

theorem n50_recovery116_slack (w M A L ε : ℝ) (b q : ℕ)
    (hq : 0 < q) (he : 0 ≤ ε) (hL : 0 ≤ L)
    (hr : log (1+3*ε)/log 2 + (b:ℝ)/(b+(q:ℝ)) ≤ 2/3)
    (sweep : ∀ l u : ℝ, log (1+3*ε)/log 2 < l → (b:ℝ)/(b+(q:ℝ)) < u →
      l+u < 1 → ∃ C : ℝ, ∀ δ : ℝ, 0 < δ → Nonempty (SweepEstimates w M A L l u C δ)) :
    let ρ := log (1+3*ε)/log 2 + (b:ℝ)/(b+(q:ℝ))
    w ≤ M + ρ*A + L*patternEntropy ρ := by
  have den : 0 < (b:ℝ)+(q:ℝ) := by positivity
  exact planarOfSweep w M A L _ _ hL
    (add_nonneg (div_nonneg (log_nonneg (by linarith)) (log_nonneg (by norm_num)))
      (div_nonneg (by positivity) den.le)) hr sweep
#print axioms n50_recovery116_endpoints
#print axioms n50_recovery116_slack
end Q484.Spectral
