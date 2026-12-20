import Q484.SignedFull.DirectPsiNodeDegree
import Q484.SignedFull.DirectPsiNodeCoeff
import Q484.SignedFull.DirectPsiTotalCard
import Q484.SignedFull.DirectPsiChartUniform
import Q484.SignedFull.DirectPsiChartDegree
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
variable {F I J A : Type} [Field F] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
theorem psiTotal_node (σ : F →+* ℂ) (T : ChosenTotalSeries I J A F)
    (small : I → F) (cut : ℕ) (node : MarkParam I J → F)
    {B M : ℝ} {D : ℕ} (hb : 1 ≤ B) (hn : ∀ i, ‖σ (node i)‖ ≤ B)
    (hs : ∀ i, ‖σ (small i)‖ ≤ B) (hm : 0 ≤ M)
    (hh : ∀ h, (PowerSeries.coeff h T).IsHomogeneous h)
    (hd : ∀ h ≤ cut, ∀ t, (chosenTotalCoeff T h t).totalDegree ≤ D)
    (hq : ∀ h ≤ cut, ∀ t, simplexMass (MvPolynomial.map σ (chosenTotalCoeff T h t)) ≤ M) :
    let p := MvPolynomial.map (eval node)
      (chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T) chosenTotalIndex small cut)
    p.totalDegree ≤ D ∧ ∀ j, ‖σ (p.coeff j)‖ ≤
      ((cut:ℝ)+1)^(Fintype.card (MarkParam I J)+1)*M*B^cut := by
  intro p
  refine ⟨psiNodeDegree _ _ _ _ _ _ (fun h h' t _ => hd h h' t),?_⟩
  intro j
  refine (chosenPsiCut_node_coeff σ node _ _ _ _ _ hb hn hs ?_ hm j).trans ?_
  · intro h h' t _ m
    have hu := simplexMass_partial (MvPolynomial.map σ (chosenTotalCoeff T h t)) {m}
    rw [Finset.sum_singleton,coeff_map] at hu
    exact hu.trans (hq h h' t)
  calc
    _ ≤ ∑ _ ∈ Finset.range (cut+1),
        ((cut:ℝ)+1)^Fintype.card (MarkParam I J)*(M*B^cut) := by
      refine Finset.sum_le_sum fun h h' => ?_
      have hc := Nat.le_of_lt_succ (Finset.mem_range.mp h')
      have hc' := (chosenTotalTerms_card T h (hh h)).trans
        (Nat.pow_le_pow_left (Nat.succ_le_succ hc) _)
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast hc') (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb hc) hm) (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ]; push_cast; ring
#print axioms psiTotal_node
end Q484.Signed.Direct
