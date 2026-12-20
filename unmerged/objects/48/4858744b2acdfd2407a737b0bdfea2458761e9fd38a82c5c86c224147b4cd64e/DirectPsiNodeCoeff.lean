import Q484.HeightFull.ChosenPsiJet

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Readout MvPolynomial
variable {I J T A F : Type} [Field F]

theorem chosenPsiCut_node_coeff (σ : F →+* ℂ) (node : MarkParam I J → F)
    (terms : ℕ → Finset T) (q : ℕ → T → MvPolynomial A F)
    (index : ∀ h, T → Fin h → MarkParam I J) (small : I → F) (cut : ℕ)
    {B M : ℝ} (_hb : 1 ≤ B) (hn : ∀ i, ‖σ (node i)‖ ≤ B)
    (hs : ∀ i, ‖σ (small i)‖ ≤ B)
    (hq : ∀ h ≤ cut, ∀ t ∈ terms h, ∀ m, ‖σ ((q h t).coeff m)‖ ≤ M)
    (hm : 0 ≤ M) (m : A →₀ ℕ) :
    ‖σ ((MvPolynomial.map (eval node) (chosenPsiCut terms q index small cut)).coeff m)‖ ≤
      ∑ h ∈ Finset.range (cut+1), ∑ _t ∈ terms h, M*B^h := by
  have hx (i : MarkParam I J) : ‖σ (eval node (smallCoordinate small i))‖ ≤ B := by
    cases i with
    | inl j => simpa only [smallCoordinate,eval_X] using hn (.inl j)
    | inr i => simpa only [smallCoordinate,eval_C] using hs i
  rw [coeff_map]
  simp only [chosenPsiCut, coeff_sum, coeff_C_mul, coeff_map]
  simp only [map_sum, map_mul, map_prod, eval_C]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h hh => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
  rw [norm_mul, norm_prod, mul_comm]
  refine mul_le_mul (hq h (Nat.le_of_lt_succ (Finset.mem_range.mp hh)) t ht m) ?_
    (Finset.prod_nonneg fun _ _ => norm_nonneg _) hm
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg (σ (eval node (smallCoordinate small (index h t i)))))
    (fun i _ => hx (index h t i)))

#print axioms chosenPsiCut_node_coeff
end Q484.Signed.Direct


