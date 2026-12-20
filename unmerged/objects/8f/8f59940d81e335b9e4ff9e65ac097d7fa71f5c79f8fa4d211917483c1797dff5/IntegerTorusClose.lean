import Q484.MixedFull.MarkedWeight
namespace Q484.Mixed
open MvPolynomial NormedSpace Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 3000000
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]

theorem integerTorusClose (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (u : T → L)
    (hu : ∀ i, ‖u i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (y : T → Fˣ)
    (hy : ∀ i, σ (y i : F) = exp (((j : L) / (N : L)) * u i) * σ (ζ i : F))
    (t : Fin d) (w : Fin d → ℤ)
    (k : Fin d → ℕ) {J cut : ℕ} (hk : (∑ i, k i) ≤ J) (hc : J ≤ cut)
    {B : ℝ} (hB : 1 ≤ B) (hBr : 1 ≤ B*r) :
    let φ := (eval (Sum.elim v u)).comp (MvPolynomial.map σ)
    let w₀ := fun i => (w i : F)
    let W := markedWeight I a t w₀
    ‖σ (torusJet y a w₀ k) - φ (correctedTorusJet I j N ζ a t W cut k)‖ ≤
      (1/2:ℝ)^(cut+1) * B^J ∧ ‖σ (torusJet y a w₀ k)‖ ≤ B^J := by
  intro φ w₀ W
  have h₁ (i : Fin d) : ‖σ (w₀ i)‖ ≤ B*r := by
    simp only [w₀, map_intCast]
    exact (IsUltrametricDist.norm_intCast_le_one L _).trans hBr
  have hl : ‖∑ i, (a i : L) * u i‖ ≤ r / 2 := by
    simpa using (exp_monomial hp hsmall hr hr1 hrp u hu a
      (show ¬p ∣ 1 from hp.not_dvd_one) 1).1
  constructor
  · refine correctedTorusClose σ hp hsmall hr hr1 hrp v u hu a hN j ζ hζ y hy t w₀ W k hk hc hB
      (markedWeight_eval σ v u a t w₀) ?_
    intro i
    rw [show φ (W i) = _ from markedWeight_eval σ v u a t w₀ i, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h₁ i) ?_)
    rw [norm_neg]
    split
    · exact hl.trans (by linarith)
    · simpa using (zero_le_one.trans hBr)
  · exact (torusJetPolynomial_close σ hp hsmall hr hr1 hrp v u hu a hN j ζ hζ y hy
      w₀ (fun i => C (w₀ i)) k cut
      (torusJetWeight_bound hp hsmall hr hr1 hrp hB _ h₁ k hk)
      (fun i => by simp)).2

#print axioms integerTorusClose
end Q484.Mixed
