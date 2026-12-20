import Q484.SignedFull.DirectPsiManyShear
import Q484.SignedFull.DirectPsiManyGeneratorCosts
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {I J K F : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    [DecidableEq (Col I J)] [Fintype (Col I J)] [Fintype J] [DecidableEq J]
set_option maxHeartbeats 2400000
theorem psiWideEntry (row col : J → I) (z : MarkParam I J → K)
    {R : ℝ} (hr : 1 ≤ R) (hz : ∀ i, ‖z i‖ ≤ R) (i j : Col I J) : ‖shearMatrix row col z i j‖ ≤ R := by
  have hw (k : Col I J) : ‖(Pi.single j (1:K) : Col I J → K) k‖ ≤ 1 := by
    rw [Pi.single_apply]; split <;> simp
  rw [shearMatrix,LinearMap.toMatrix'_apply]
  change ‖cross row col z Finset.univ (Pi.single j 1) i +
    shift z i * (Pi.single j (1:K) : Col I J → K) .scalar‖ ≤ R
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · cases i with
    | center t =>
      simp only [cross, Finset.mem_univ, if_true]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hw _).trans hr) ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul,norm_neg]; exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hz _)
      · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans (hz _)
    | _ => exact (hw _).trans hr
  · rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hw _)).trans ?_
    cases i <;> simp [shift,hz,zero_le_one.trans hr]

theorem psiManyShearWide {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (σ : F →+* K) (z : MarkParam I J → K) (n : ℕ) (g₂ : PsiAxis I → F)
    (A p : ℕ) [hp : Fact p.Prime] (hzunit : ∀ i, ‖z i‖ ≤ (p:ℝ)^A)
    (hg : ∀ i, ‖σ (g₂ i) / 2‖ ≤ ((p:ℝ)^3)^3) :
    let W' := fun i j => ∑ t, C (shearMatrix row col z t (e i)) *
      MvPolynomial.map σ (chosenManyGeneratorField (n:F) g₂ t j)
    (∀ i j, (W' i j).totalDegree ≤ 2) ∧
    (∀ i j m, ‖(W' i j).coeff m‖ ≤ Real.exp ((9+(A:ℝ))*Real.log p)) := by
  intro W'

  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hs (t k : Col I J) : shearMatrix row col (fun _ => (0:K)) t k =
      if t = k then 1 else 0 := by
    rw [shearMatrix,LinearMap.toMatrix'_apply]
    cases t <;> simp [shearLinear, cross, shift, Pi.single_apply]
  have hh (t : Col I J) (j : ChosenGenerator I J) :
      (MvPolynomial.map σ (chosenManyGeneratorField (n:F) g₂ t j)).totalDegree ≤ 2 ∧
      ∀ m, ‖(MvPolynomial.map σ (chosenManyGeneratorField (n:F) g₂ t j)).coeff m‖ ≤
        Real.exp (9*Real.log p) := by
    have ht := psiManyShear e row col σ (fun _ => 0) n g₂ (by simp) p hg
    constructor
    · simpa [hs, apply_ite C] using ht.1 (e.symm t) j
    · intro m
      simpa [hs, apply_ite C] using ht.2 (e.symm t) j m
  constructor
  · intro i j
    unfold W'
    refine totalDegree_finsetSum_le fun t _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact (hh t j).1
  intro i j m
  unfold W'
  rw [coeff_sum,add_mul,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by linarith)]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro t _
  rw [coeff_C_mul,norm_mul,mul_comm]
  exact mul_le_mul ((hh t j).2 m) (psiWideEntry row col z (one_le_pow₀ hp1) hzunit t (e i))
    (norm_nonneg _) (Real.exp_pos _).le
#print axioms psiManyShearWide
end Q484.Signed.Direct
