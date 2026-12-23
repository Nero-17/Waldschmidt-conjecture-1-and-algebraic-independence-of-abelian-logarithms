import JActualAppOriginal
namespace Q484.Spectral
open Q484.Unnumbered20 Real Filter Topology MeasureTheory Q484.Tensor Q484.OneEquation
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

theorem n50_recovery113_from_split (extension : atg33Placement25) (comparison : atg34Comparison25)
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
    ρ ≤ 2/3 → (∑ j, (log (Fintype.card (B j)) / log 2) * Q484.Tensor.δ (p '' support j)) ≤
      M + ρ * A + L * patternEntropy ρ := by

  have hE : E = originalIndicator support B D read - Z - G := by
    rw [split]
    abel
  rw [hE]
  exact actualOriginal29 extension comparison boundary e support B hb hs D read p x hp hx
    Z G b q hZ hG M A L hq hM ha hL budget main

/- 5145–55. In actualOriginal29 the single probeOriginalData transports
E = Y-Z-G, Z, G using the same read and originalEquiv. Its split, error,
den and divisible fill the first four cells fields. Fintype.card_congr
transports the diameter budget A. At the same f and target proof the first
projection of main controls the full diagonal by L. Nonvanishing of the
cell array implies nonvanishing of data.Z, so data.read and the second
projection give M. Injectivity of x is the distinct-site premise.
milneCompleteThreshold passes precisely these witnesses to actualCompleteMeshZero29. -/
#print axioms n50_recovery113_from_split
end Q484.Spectral
