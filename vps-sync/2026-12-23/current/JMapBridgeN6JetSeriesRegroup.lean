import JMapBridgeN6JetThreeBoundaryFromSeries

namespace Q484.Arch

/- N6Jet, TeX 842–881. For the original product and exponential expansion,
replace ι,p,c by its actual labels, multi-indices and coefficients, and
r,f by the common radius and original boundary function. Prove hrad and
hvalue for that ungrouped expansion. Use the resulting series as ha of
n6JetThreeBoundaryFromSeries after identifying the collected coefficients.
The other three series and the boundary error bounds remain separate inputs. -/
theorem n6JetSeriesRegroup {ι : Type*} {d : ℕ}
    (p : ι → Fin d → ℕ) (c : ι → ℂ) (r : ℝ) (f : (Fin d → ℂ) → ℂ)
    (hrad : Summable (fun i => ‖c i * (r : ℂ) ^ (∑ k, p i k)‖))
    (hvalue : ∀ z : Fin d → ℂ, (∀ k, ‖z k‖ = 1) →
      HasSum (fun i => c i * (r : ℂ) ^ (∑ k, p i k) * ∏ k, z k ^ p i k) (f z)) :
    N6JetRadiusSeries r (fun j => ∑' i, if p i = j then c i else 0) f := by
  classical
  let a := fun j : Fin d → ℕ => ∑' i, if p i = j then c i else 0
  have fiber (j : Fin d → ℕ) : a j = ∑' i : p ⁻¹' {j}, c i.val := by
    rw [tsum_subtype (p ⁻¹' {j}) c]
    apply tsum_congr
    intro i
    by_cases h : p i = j <;> simp [Set.indicator, h]
  change N6JetRadiusSeries r a f
  constructor
  · apply Summable.norm
    refine (HasSum.congr_fun (hrad.of_norm.hasSum.tsum_fiberwise p) ?_).summable
    intro j
    rw [fiber, ← tsum_mul_right]
    apply tsum_congr
    intro i
    have h : p i.val = j := i.property
    rw [h]
  · intro z hz
    refine ((hvalue z hz).tsum_fiberwise p).congr_fun ?_
    intro j
    rw [fiber, ← tsum_mul_right, ← tsum_mul_right]
    apply tsum_congr
    intro i
    have h : p i.val = j := i.property
    rw [h]

#print axioms n6JetSeriesRegroup
end Q484.Arch
