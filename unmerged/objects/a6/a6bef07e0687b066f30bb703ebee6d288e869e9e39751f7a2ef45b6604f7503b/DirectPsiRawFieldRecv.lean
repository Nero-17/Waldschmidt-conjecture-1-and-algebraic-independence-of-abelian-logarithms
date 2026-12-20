import Q484.SignedFull.DirectPsiRawFieldBound
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid Q484.Smooth Q484.Readout MvPolynomial
open scoped Classical
noncomputable section
variable {I J F : Type} [Field F] [CharZero F] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (n : ℕ) (g₂ : F) (t : I → F) (row col : J → I) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 3500000

theorem rawPsiField_recv {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : F →+* K) {H : ℝ} (hH : 1 ≤ H) (h2 : ‖φ (2:F)⁻¹‖ ≤ H)
    (hg : ‖φ (g₂/2)‖ ≤ H) (ht : ∀ i, ‖φ (t i)‖ ≤ H)
    (i : Fin d) (j : PsiGenerator I J) (m : PsiGenerator I J →₀ ℕ) :
    ‖φ ((rawPsiField n g₂ t row col e i j).coeff m)‖ ≤ 8+H+H^2 := by
  let B := fun (p : MvPolynomial (PsiGenerator I J) F) (a : ℝ) =>
    ∀ m, ‖φ (p.coeff m)‖ ≤ a
  have ct {x : F} {a : ℝ} (h : ‖φ x‖ ≤ a) : B (C x) a := by
    intro m
    rw [coeff_C]
    split
    · exact h
    · simpa using (norm_nonneg _).trans h
  have nat (r : ℕ) : ‖φ (r:F)‖ ≤ 1 := by
    rw [map_natCast]
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih (by simp))
  rw [← mul_one (8+H+H^2)]
  refine rawPsiField_bound n g₂ t row col e i B (fun hp hab m => (hp m).trans hab) ?_ ?_ ?_
    ?_ hH le_rfl (ct (by simpa using (nat 6).trans (show (1:ℝ) ≤ 6 by norm_num)))
    (ct h2) (ct hg) (fun l => ct (ht l)) ?_ j m
  · intro p q a b hp hq m
    rw [p.as_sum,Finset.sum_mul,coeff_sum,map_sum]
    have ha := (norm_nonneg _).trans (hp 0)
    have hb := (norm_nonneg _).trans (hq 0)
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ha hb) ?_
    intro r _
    rw [coeff_monomial_mul']
    split
    · rw [map_mul,norm_mul]
      exact mul_le_mul (hp _) (hq _) (norm_nonneg _) ha
    · rw [map_zero,norm_zero]; exact mul_nonneg ha hb
  · intro p q a b hp hq m
    rw [MvPolynomial.coeff_add,map_add]
    exact (norm_add_le _ _).trans (add_le_add (hp _) (hq _))
  · intro p a hp m
    rw [coeff_neg,map_neg,norm_neg]; exact hp m
  · intro l m
    rw [coeff_X]; split <;> simp
  · intro l
    apply ct
    have hn := nat n
    rw [map_natCast] at hn
    cases l <;> simp [chosenPhysicalTangent,Pi.single_apply] <;> split <;> simp [hn]
#print axioms rawPsiField_recv
end
end Q484.Signed.Direct
