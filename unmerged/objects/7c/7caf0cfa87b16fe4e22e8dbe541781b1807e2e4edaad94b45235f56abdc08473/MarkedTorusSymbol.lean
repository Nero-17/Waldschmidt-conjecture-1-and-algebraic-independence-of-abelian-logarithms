import Q484.MixedFull.MarkedTaylorSeries
import Q484.MixedFull.MarkedWeight
namespace Q484.Mixed
open MvPolynomial Filter Topology
open scoped Classical
variable {F I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}
set_option maxHeartbeats 2000000
noncomputable def markedTorusSymbol (s L : (Fin d → ℂ) →L[ℂ] ℂ)
    (b : ℂ) (cut : ℕ) (y : Fin d → ℂ) :=
  Complex.exp (L y) * ∑ h ∈ Finset.range (cut+1), (s y * b)^h / (h.factorial : ℂ)

theorem markedTorusSymbol_analytic (s L : (Fin d → ℂ) →L[ℂ] ℂ)
    (b : ℂ) (cut : ℕ) (y : Fin d → ℂ) :
    AnalyticAt ℂ (markedTorusSymbol s L b cut) y := by
  unfold markedTorusSymbol
  apply AnalyticAt.mul ((L.analyticAt y).cexp)
  apply Finset.analyticAt_fun_sum
  intro h _
  simp only [div_eq_mul_inv]
  exact (((s.analyticAt y).mul analyticAt_const).pow _).mul analyticAt_const

theorem markedTorusSymbol_series (τ : F →+* ℂ) (x : I ⊕ T → F)
    (j N : ℕ) (ζ : T → Fˣ) (a : T → ℤ) (t : Fin d)
    (w : Fin d → F) (cut : ℕ) (v : Fin d → Fin d → ℂ) (y : Fin d → ℂ)
    (s L : (Fin d → ℂ) →L[ℂ] ℂ)
    (hs : s y = (j : ℂ) / N) (hL : Complex.exp (L y) = ∏ i, τ (ζ i : F) ^ a i)
    (ht : ∀ i, s (v i) = if i=t then 1 else 0)
    (hw : ∀ i, L (v i) = τ (w i) - if i=t then ∑ r, (a r : ℂ) * τ (x (.inr r)) else 0)
    (z : Fin d → ℂ) :
    HasSum (fun k => τ (eval x (correctedTorusJet I j N ζ a t (markedWeight I a t w) cut k)) *
      ∏ i, z i ^ k i)
      (markedTorusSymbol s L (∑ r, (a r : ℂ) * τ (x (.inr r))) cut (y + ∑ i, z i • v i)) := by
  have h₁ : s (y + ∑ i, z i • v i) = (j : ℂ) / N + z t := by
    simp [map_add, map_sum, map_smul, hs, ht, smul_eq_mul]
  have h₂ (i : Fin d) : τ (eval x (markedWeight I a t w i)) = L (v i) := by
    rw [hw]
    by_cases e : i=t <;> simp [markedWeight, markedTorusLinear, e]
  have h₃ : L (y + ∑ i, z i • v i) = L y + ∑ i, τ (eval x (markedWeight I a t w i)) * z i := by
    simp only [map_add, map_sum, map_smul, smul_eq_mul, h₂, mul_comm]
  unfold markedTorusSymbol
  rw [h₁, h₃, Complex.exp_add, hL, mul_right_comm]
  exact correctedTorusJet_hasSum τ x j N ζ a t _ cut z
#print axioms markedTorusSymbol_series
end Q484.Mixed
