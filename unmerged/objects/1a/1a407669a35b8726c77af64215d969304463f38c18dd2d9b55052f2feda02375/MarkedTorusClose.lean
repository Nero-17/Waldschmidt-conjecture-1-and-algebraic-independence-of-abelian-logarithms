import Q484.MixedFull.MarkedTorusPolynomial
import Q484.MixedFull.MarkedExpJet

namespace Q484.Mixed
open MvPolynomial NormedSpace Q484.HeightGrid
open scoped Classical
set_option maxHeartbeats 1800000
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}
    [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]

theorem markedTorusClose (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hsmall : ‖(p : L)‖ < 1) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (hrp : r ^ (p - 1) ≤ ‖(p : L)‖) (v : I → L) (u : T → L)
    (hu : ∀ i, ‖u i‖ ≤ r / 2) (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (y : T → Fˣ)
    (hy : ∀ i, σ (y i : F) = exp (((j : L) / (N : L)) * u i) * σ (ζ i : F))
    (t : Fin d) (k : Fin d → ℕ) (cut : ℕ) :
    let φ := (eval (Sum.elim v u)).comp (MvPolynomial.map σ)
    let c := ∏ i, σ (y i : F) ^ a i
    let l := ∑ i, (a i : L) * u i
    ‖c * markedExpJet t l k - φ (markedTorusPolynomial I j N ζ a t k cut)‖ ≤
      (1/2:ℝ)^(cut+1) ∧ ‖c * markedExpJet t l k‖ ≤ 1 := by
  intro φ c l
  obtain ⟨hs,hg⟩ := characterLayer_series σ hp hsmall hr hr1 hrp v u hu a hN j ζ hζ
  obtain ⟨he,hz⟩ := jetCut_error (fun x y => IsUltrametricDist.norm_add_le_max x y)
    (characterLayer I j N ζ a) φ (cut-k t) 1 (1/2) zero_le_one (by norm_num) (by norm_num)
    (fun h => by simpa only [one_mul] using hg h) _ hs
  have hl : ‖l‖ ≤ r / 2 := by
    simpa [l] using (exp_monomial hp hsmall hr hr1 hrp u hu a
      (show ¬p ∣ 1 from hp.not_dvd_one) 1).1
  have hb := exp_term_half hp hsmall hr hr1 hrp hl (k t)
  have hm : φ (markedTorusLinear I F a) = l := by
    simp [φ, markedTorusLinear,l]
  have hc (x : F) : φ (C x) = σ x := by simp [φ]
  unfold markedTorusPolynomial markedExpJet
  split
  · rw [map_mul, map_mul, map_pow, hm, hc, map_inv₀, map_natCast, ← div_eq_mul_inv,
        ← sub_mul, norm_mul, norm_mul]
    simp only [c,hy,one_mul] at *
    constructor
    · refine (mul_le_mul he hb (norm_nonneg _) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    · refine (mul_le_mul hz hb (norm_nonneg _) zero_le_one).trans ?_
      rw [one_mul]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  · simp
    positivity

#print axioms markedTorusClose
end Q484.Mixed
