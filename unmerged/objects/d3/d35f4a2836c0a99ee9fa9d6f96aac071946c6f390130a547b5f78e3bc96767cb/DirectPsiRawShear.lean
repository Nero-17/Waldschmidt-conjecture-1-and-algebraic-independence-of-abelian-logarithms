import Q484.HeightFull.ChosenGeneratorCosts
import Q484.HeightFull.MarkedPsiGaussAt

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal MvPolynomial
open scoped Classical
variable {I J K F : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    [DecidableEq (Col I J)]
set_option maxHeartbeats 2400000

private theorem psiGenCoeff (n : ℕ) (g : K) (i : Col I J) (j : ChosenGenerator I J)
    (m : ChosenGenerator I J →₀ ℕ) :
    ‖(chosenGeneratorField (n:K) g i j).coeff m‖ ≤ max 1 ‖g/2‖ := by
  have hn := IsUltrametricDist.norm_natCast_le_one K n
  have h6 : ‖(6:K)‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K 6
  have hx (v : ChosenGenerator I J) : ‖(X v : MvPolynomial _ K).coeff m‖ ≤ 1 := by
    rw [MvPolynomial.coeff_X]; split <;> simp
  have hc (x : K) : ‖(C x : MvPolynomial (ChosenGenerator I J) K).coeff m‖ ≤ ‖x‖ := by
    rw [MvPolynomial.coeff_C]; split <;> simp
  have ht (t : I ⊕ (Fin 2 ⊕ Fin 2)) : ‖chosenFactor (n:K) t‖ ≤ 1 := by
    cases t <;> simp [chosenFactor,hn]
  have hmul (t : I ⊕ (Fin 2 ⊕ Fin 2)) (p : MvPolynomial (ChosenGenerator I J) K)
      (hp : ‖p.coeff m‖ ≤ max 1 ‖g/2‖) :
      ‖(p * (if i = chosenAxis t 0 then C (chosenFactor (n:K) t) else 0)).coeff m‖ ≤ max 1 ‖g/2‖ := by
    split
    · rw [mul_comm,coeff_C_mul,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ht t)).trans hp
    · simp
  have h1 : (1:ℝ) ≤ max 1 ‖g/2‖ := le_max_left _ _
  rcases j with _ | (⟨t,r⟩|⟨j,b⟩)
  · simp only [chosenGeneratorField]
    split
    · rw [MvPolynomial.coeff_one]; split <;> simp
    · simp
  · fin_cases r
    · simp only [chosenGeneratorField, Matrix.cons_val_zero,MvPolynomial.coeff_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hmul t _ ((hx _).trans h1)))
      split
      · exact ((hc _).trans (ht t)).trans h1
      · simp
    · simp only [chosenGeneratorField, Matrix.cons_val_one]
      exact hmul t _ ((hx _).trans h1)
    · change ‖((C 6 * X (.inr (.inl (t,1)) : ChosenGenerator I J)^2 - C (g/2)) *
        (if i = chosenAxis t 0 then C (chosenFactor (n:K) t) else 0)).coeff m‖ ≤ _
      apply hmul
      rw [MvPolynomial.coeff_sub,sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [coeff_C_mul,norm_mul]
        apply le_trans _ h1
        refine mul_le_one₀ h6 (norm_nonneg _) ?_
        rw [MvPolynomial.coeff_X_pow]; split <;> simp
      · rw [norm_neg]; exact (hc _).trans (le_max_right _ _)
  · simp only [chosenGeneratorField]
    split
    · rw [coeff_C_mul,norm_mul]
      refine (mul_le_one₀ ?_ (norm_nonneg _) (hx _)).trans h1
      split <;> simpa using hn
    · simp

variable [Fintype (Col I J)] [Fintype J] [DecidableEq J]
theorem psiRawShearEntry (row col : J → I) (z : MarkParam I J → K)
    (hz : ∀ i, ‖z i‖ ≤ 1) (i j : Col I J) : ‖shearMatrix row col z i j‖ ≤ 1 := by
  have hw (k : Col I J) : ‖(Pi.single j (1:K) : Col I J → K) k‖ ≤ 1 := by
    rw [Pi.single_apply]; split <;> simp
  rw [shearMatrix,LinearMap.toMatrix'_apply]
  change ‖cross row col z Finset.univ (Pi.single j 1) i +
    shift z i * (Pi.single j (1:K) : Col I J → K) .scalar‖ ≤ 1
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · cases i with
    | center t =>
      simp only [cross, Finset.mem_univ, if_true]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw _) ?_)
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul,norm_neg]; exact mul_le_one₀ (hz _) (norm_nonneg _) (hw _)
      · rw [norm_mul]; exact mul_le_one₀ (hz _) (norm_nonneg _) (hw _)
    | _ => exact hw _
  · rw [norm_mul]
    refine mul_le_one₀ ?_ (norm_nonneg _) (hw _)
    cases i <;> simp [shift,hz]

theorem psiRawShear {d : ℕ} (e : Fin d ≃ Col I J) (row col : J → I)
    (σ : F →+* K) (z : MarkParam I J → K) (n : ℕ) (g₂ : F)
    (hz : ∀ i, ‖z i‖ ≤ 1) :
    let G := Real.log (max 1 ‖σ (g₂/2)‖)
    let W' := fun i j => ∑ t, C (shearMatrix row col z t (e i)) *
      MvPolynomial.map σ (chosenGeneratorField (n:F) g₂ t j)
    (∀ i j, (W' i j).totalDegree ≤ 2) ∧
    (∀ i j m, ‖(W' i j).coeff m‖ ≤ Real.exp G) := by
  intro G W'
  constructor
  · intro i j
    unfold W'
    refine totalDegree_finsetSum_le fun t _ => ?_
    rw [chosenGeneratorField_map]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact chosenGeneratorDegree _ _ _ _
  · intro i j m
    unfold W' G
    rw [coeff_sum,Real.exp_log (by positivity)]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro t _
    rw [coeff_C_mul,norm_mul,chosenGeneratorField_map,map_natCast,map_div₀,map_ofNat]
    exact (mul_le_of_le_one_left (norm_nonneg _) (psiRawShearEntry row col z hz t (e i))).trans
      (psiGenCoeff n (σ g₂) t j m)

#print axioms psiRawShear
end Q484.Signed.Direct
