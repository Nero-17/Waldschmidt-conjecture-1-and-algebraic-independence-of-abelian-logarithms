import Q484.MixedFull.TrueProductBound
import Q484.MixedFull.TrueReceiveScale
open Q484.Scales

namespace Q484.Mixed
open MvPolynomial NormedSpace
open scoped Classical
set_option maxHeartbeats 2200000
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}
    [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]

theorem trueProductScaled (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hpv : ‖(p : L)‖ = (p:ℝ)⁻¹)
    (point : I ⊕ T → L) (hu : ∀ i, ‖point (.inr i)‖ ≤ (p:ℝ)⁻¹ / 2)
    (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (y : T → Fˣ)
    (hy : ∀ i, σ (y i : F) = exp (((j : L) / (N : L)) * point (.inr i)) * σ (ζ i : F))
    (t : Fin d) (w : Fin d → ℤ)
    (first : (Fin d → ℕ) → F) (P : (Fin d → ℕ) → MvPolynomial (I ⊕ T) F)
    {bits m r d₀ cut : ℕ} {H δ : ℝ}
    (hm : 1 ≤ m) (hδ : 0 < δ) (hw : d₀+3 ≤ r) (hw' : 41 ≤ r)
    (hc : jetOrder m ≤ cut) :
    let R := smoothR m
    let J := jetOrder m
    let B := (2:ℝ)^bits * (max 1 H)^⌊(m:ℝ)*R^(d₀+3)⌋₊ / δ^J
    5 ≤ R → H ≤ (2:ℝ)^R → δ⁻¹ ≤ (2:ℝ)^R → (p:ℝ) ≤ (2:ℝ)^R →
    (bits:ℝ) ≤ m * R^(d₀+3) →
    let φ := (eval point).comp (MvPolynomial.map σ)
    let second := torusJet y a (fun i => (w i : F))
    (∀ k, (∑ i, k i) ≤ J →
      ‖σ (first k) - φ (P k)‖ ≤ B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J ∧
      ‖φ (P k)‖ ≤ B * (p:ℝ)^J) →
    ∀ k, (∑ i, k i) ≤ J →
      ‖σ (jetConvolution first second k)‖ ≤ (2:ℝ)^((m:ℝ)*R^(r+r+1)) := by
  intro R J B hR hh hi hpr hb φ second ha k hk
  have hB : 0 ≤ B := by unfold B; positivity
  exact (trueProductBound σ hp hpv point hu a hN j ζ hζ y hy t w first P hc hB ha k hk).trans
    (trueReceiveFixed hm hδ hw hw' hR hh hi hpr hb)

#print axioms trueProductScaled
end Q484.Mixed
