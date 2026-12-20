import Q484.HeightFull.ReceiveChartSite
import Q484.HeightGrid.SeriesDenom
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix NumberField
noncomputable section
variable {I J F : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cm_chart_clear (r : ℕ) {d : ℕ} {V : Type} (u : V → MarkParam I J)
    (D : MvPolynomial V F) (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (hd : clearsGrid d (rename u D)) (ht : ∀ w, clearsGrid d (T w))
    (w : Word I J r) : clearsGrid d (chartWords r u D T w) := by
  have aux : clearsGrid d (∑ l, T l * C (pureCoordinates (2*r) (direction I J F) l)) := by
    refine clearsGrid.sum _ _ _ ?_
    intro l _
    have dir (j : Col I J) : direction I J F j = 0 ∨ direction I J F j = 1 := by
      cases j <;> simp [direction, rawFrame, Matrix.one_apply] <;> split <;> simp
    by_cases h : ∃ i, direction I J F (l i) = 0
    · obtain ⟨i,hi⟩ := h
      have hz : pureCoordinates (2*r) (direction I J F) l = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hi
      exact ⟨0, by simp [hz]⟩
    · have ho : pureCoordinates (2*r) (direction I J F) l = 1 :=
        Finset.prod_eq_one fun i _ => (dir (l i)).resolve_left fun e => h ⟨i,e⟩
      simpa only [ho,map_one,mul_one] using ht l
  unfold chartWords
  split
  · obtain ⟨b,hb⟩ := hd
    obtain ⟨c,hc⟩ := aux
    obtain ⟨a,ha⟩ := ht w
    exact ⟨a+(b-c), by rw [mul_add,mul_sub,ha,hb,hc,map_add,map_sub]⟩
  · simpa using ht w

theorem cm_chart_error (r : ℕ) {V : Type} (u : V → MarkParam I J)
    (D : MvPolynomial V F) (T : Word I J r → MvPolynomial (MarkParam I J) F)
    (φ : MvPolynomial (MarkParam I J) F →+* ℂ)
    (M y : Word I J r → ℂ) {δ ε tolerance : ℝ}
    (hd : ‖φ (rename u D) - ∑ w, M w * pureCoordinates (2*r) (direction I J ℂ) w‖ ≤ δ)
    (ht : ∑ w, ‖M w - φ (T w)‖ ≤ ε)
    (cost : ε * ‖y‖ + (δ + ε) * ‖y (fun _ => .scalar)‖ ≤ tolerance) :
    ‖(∑ w, φ (chartWords r u D T w) * y w) - ∑ w, M w * y w‖ ≤ tolerance := by
  rw [chartWords_arch_eq, add_sub_right_comm]
  refine (norm_add_le _ _).trans ((add_le_add ?_ ?_).trans cost)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    rw [← Finset.sum_sub_distrib,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ => by
      rw [← sub_mul,norm_mul,norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ w) (norm_nonneg _))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (chartWords_arch_residual r u D T φ M hd ht) (norm_nonneg _)
end
end Q484.HeightGrid
