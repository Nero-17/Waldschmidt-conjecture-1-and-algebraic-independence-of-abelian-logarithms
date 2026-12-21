import Q484.Local.ReceivingTail
import Q484.MixedFull.GridSectionJets

namespace Q484.Mixed
open Q484.Local MvPolynomial

theorem grid_section_tail {F L I : Type} [Field F] [NontriviallyNormedField L]
    [CompleteSpace L] [IsUltrametricDist L] (σ : F →+* L) (v : I → L)
    (P : ℕ → MvPolynomial I F) {value : L} {H prec : ℝ}
    (deg : ∀ h, (P h).totalDegree ≤ h)
    (series : HasSum (fun h => eval v (MvPolynomial.map σ (P h))) value)
    (bound : ∀ h, ‖eval v (MvPolynomial.map σ (P h))‖ ≤ H * (1/2 : ℝ)^h)
    (cost : H ≤ (2 : ℝ)^prec) (hp : 0 ≤ prec) :
    let cut := ⌈41 * prec⌉₊
    let Q := ∑ h ∈ Finset.range (cut + 1), P h
    Q.totalDegree ≤ cut ∧
    ‖value - eval v (MvPolynomial.map σ Q)‖ ≤ (2 : ℝ)^(-40 * prec) := by
  intro cut Q
  constructor
  · exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun h hh =>
      (deg h).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hh)))
  · let a := fun h => eval v (MvPolynomial.map σ (P h))
    have hgauss : ∀ h, ‖a h‖ * 2^h ≤ H := by
      intro h
      refine (mul_le_mul_of_nonneg_right (bound h) (by positivity : (0 : ℝ) ≤ 2^h)).trans ?_
      rw [mul_assoc, ← mul_pow]
      norm_num
    have hs : value = ∑' h : ℕ, a h * (1 : L)^h := by
      simpa only [one_pow, mul_one, a] using series.tsum_eq.symm
    have ht := receivingSeriesTail (K := L) (δ := 2) (c := 1) (C := 41)
      IsUltrametricDist.norm_add_le_max a 1 value (by norm_num) hs hgauss cost
      (by norm_num [Real.rpow_neg]) hp (by norm_num) (by norm_num)
    simpa only [Q, cut, map_sum, one_pow, mul_one, a] using ht

end Q484.Mixed
