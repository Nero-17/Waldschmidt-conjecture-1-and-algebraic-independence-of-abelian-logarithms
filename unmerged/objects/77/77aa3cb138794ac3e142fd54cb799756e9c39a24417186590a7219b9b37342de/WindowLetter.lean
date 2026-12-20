import Q484.SingleCrystal.WindowPrice
import Q484.JointCrystal.ManyArithmeticPerturb
import Q484.Quant.DiscEmbedding
namespace Q484.SingleCrystal
open Q484.JointCrystal Q484.Quant Q484.Scales Filter

def LetterApprox {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (X Y : E) (gap : ℝ) : Prop :=
  ∃ (n l : ℕ) (a : Fin n → E) (x y : Fin n → Fin l → ℂ) (B ε : ℝ),
    1 ≤ B ∧ 0 ≤ ε ∧
    (∀ j i, ‖x j i‖ ≤ B) ∧ (∀ j i, ‖y j i‖ ≤ B) ∧ (∀ j i, ‖x j i - y j i‖ ≤ ε) ∧
    (∑ j, ‖a j‖ * ((l : ℝ) * ε * B ^ l)) ≤ gap ∧
    X = ∑ j, (∏ i, x j i) • a j ∧ Y = ∑ j, (∏ i, y j i) • a j

theorem LetterApprox.near {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : E} {gap : ℝ} (h : LetterApprox X Y gap) : ‖X - Y‖ ≤ gap := by
  obtain ⟨n,l,a,x,y,B,ε,hB,hε,hx,hy,he,cap,rfl,rfl⟩ := h
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans cap)
  intro j _
  rw [← sub_smul,norm_smul,mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa using many_product_perturb Finset.univ (x j) (y j) hB hε (hx j) (hy j) (he j)

theorem windowGain {m D : ℕ → ℕ} (h : PaperScale m D) {α a L C : ℝ}
    (hα : 0 < α) (ha : α < a) (hL : 0 < L) (hC : 0 < C) (c : ℝ) :
    ∀ᶠ i in atTop, (m i:ℝ) * smoothR (m i)^c + 2 * (upperQ α (m i) (D i):ℝ) ≤
      (precision ((a+α)/2) (m i) (D i) / 3 / L - 1) * C := by
  filter_upwards [station_floor h hα ha (show 0 < 2*L by positivity) hC c,
    h.m_top.eventually (eventually_gt_atTop 0)] with i hi hm
  obtain ⟨n,hn,hg⟩ := hi
  have hs := smoothR_pos (m i)
  have hn0 : 0 < (n:ℝ) := pos_of_mul_pos_left
    (lt_of_lt_of_le (by positivity) hg) hC.le
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_pos.mp hn0))
  refine hg.trans (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr ?_) hC.le)
  apply (le_div_iff₀ hL).mpr
  exact le_trans (mul_le_mul_of_nonneg_right (show (n:ℝ)+1 ≤ 2*n by linarith) hL.le)
    (by linarith only [hn])

#print axioms LetterApprox.near
#print axioms windowGain
end Q484.SingleCrystal
