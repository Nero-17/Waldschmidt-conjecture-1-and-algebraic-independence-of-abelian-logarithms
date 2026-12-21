import JAATorTubes

open scoped NNReal

namespace Q484.Local

theorem fwQuotientDist {V : Type} [SeminormedAddCommGroup V]
    (Λ : AddSubgroup V) (x y : V) :
    dist (QuotientAddGroup.mk x : V ⧸ Λ) (QuotientAddGroup.mk y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  change ‖(QuotientAddGroup.mk (x - y) : V ⧸ Λ)‖ ≤ ‖x - y‖
  apply QuotientAddGroup.norm_mk_le_norm

theorem fwQuotientGrid {n d : ℕ} (Λ : AddSubgroup (Fin d → ℝ))
    (x a : Fin d → ℝ) (k : Fin d → Fin n)
    (h : ∀ i, |x i - (a i + (k i : ℝ) / n)| ≤ 1 / (2 * (n : ℝ))) :
    dist (QuotientAddGroup.mk x : (Fin d → ℝ) ⧸ Λ)
      (QuotientAddGroup.mk (fun i => a i + (k i : ℝ) / n)) ≤ 1 / (2 * (n : ℝ)) := by
  refine (fwQuotientDist Λ x (fun i => a i + (k i : ℝ) / n)).trans ?_
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)))).2
  intro i
  simpa only [Pi.sub_apply, Real.norm_eq_abs] using h i

theorem fwProjectedTube {n d : ℕ} (Λ : AddSubgroup (Fin d → ℝ))
    (x a : Fin d → ℝ) (k : Fin d → Fin n)
    (h : ∀ i, |x i - (a i + (k i : ℝ) / n)| ≤ 1 / (2 * (n : ℝ)))
    {E : Type} [SeminormedAddCommGroup E] (f : ((Fin d → ℝ) ⧸ Λ) → E)
    {K : ℝ≥0} (hf : LipschitzWith K f) {b η : ℝ} (hn : 1 / (n : ℝ) ≤ η)
    (hc : ‖f (QuotientAddGroup.mk (fun i => a i + (k i : ℝ) / n))‖ ≤ b * η) :
    ‖f (QuotientAddGroup.mk x)‖ ≤ (b + (K : ℝ) * (1 / 2)) * η := by
  apply fwTubeShift f hf hc
  refine (fwQuotientGrid Λ x a k h).trans ?_
  calc
    _ = (1 / 2 : ℝ) * (1 / (n : ℝ)) := by simp only [div_eq_mul_inv, mul_inv_rev]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by norm_num)

end Q484.Local
