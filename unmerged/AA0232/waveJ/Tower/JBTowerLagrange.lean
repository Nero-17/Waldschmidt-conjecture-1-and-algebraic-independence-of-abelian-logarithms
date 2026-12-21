import JATowerCorrection

namespace Q484.Local
open Q484.HeightGrid

noncomputable def towerLagrangeBudget (T c : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), ∑ bad : Finset (Fin t), ∑ h : Fin c, ∑ j : Fin t,
    ‖rowLagrange (rowNode ℂ) bad c h j‖

theorem towerLagrangeBudget_nonneg (T c : ℕ) : 0 ≤ towerLagrangeBudget T c := by
  unfold towerLagrangeBudget
  repeat' first | apply Finset.sum_nonneg; intro _ _ | exact norm_nonneg _

theorem towerLagrangeBudget_le {t T : ℕ} (ht : t ≤ T)
    (bad : Finset (Fin t)) (c : ℕ) (h : Fin c) (j : Fin t) :
    ‖rowLagrange (rowNode ℂ) bad c h j‖ ≤ towerLagrangeBudget T c := by
  unfold towerLagrangeBudget
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) (Finset.mem_range.mpr (Nat.lt_succ_of_le ht)))
  · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) (Finset.mem_univ bad))
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => ?_) (Finset.mem_univ h))
      · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      · exact Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  · exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg
      (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))

theorem towerLagrangeUniform (ρ : ℝ) (hρ : 8 ≤ ρ) (N c : ℕ)
    (enough : ⌈ρ^60⌉₊ ≤ N) (g : Fin (N / ⌈ρ^60⌉₊))
    (bad : Finset (Fin (towerBlockLength N ⌈ρ^60⌉₊ g))) (_hc : bad.card ≤ c) :
    ∀ h j, ‖rowLagrange (rowNode ℂ) bad c h j‖ ≤ towerLagrangeBudget (2 * ⌈ρ^60⌉₊) c :=
  towerLagrangeBudget_le (towerGridLengthBudget ρ hρ N enough g).2 bad c

end Q484.Local
