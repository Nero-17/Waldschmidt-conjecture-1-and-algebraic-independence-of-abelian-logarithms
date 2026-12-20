import Q484.HeightFull.ChosenStage
import Q484.Scales.Paper
namespace Q484.Height
open Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout Q484.Stopping Q484.Criterion
open Q484.Scales Q484.Signed Filter MvPolynomial
theorem chosenResidualSize {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (k eD : ℕ) :
    ∀ᶠ i in atTop, (auxU k (seq i))^100 ≤ seq i ∧
      ∀ d : ℕ, d ≤ seq i ^ eD → (auxU k (seq i))^100*d+1 ≤ seq i ^ (eD+2) := by
  have h := exp_little (F := fun i => (auxU k (seq i):ℝ)) (G := fun i => (seq i:ℝ))
    ((scale.m_top.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (tendsto_natCast_atTop_atTop.comp scale.m_top)
    (((U_log k).comp_tendsto scale.m_top).trans (scale.log_R.trans scale.log_D))
    ((100:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)
  filter_upwards [h.def (show (0:ℝ) < 1 by norm_num),
    scale.m_top.eventually (eventually_ge_atTop 2)] with i hu hm
  rw [Real.rpow_natCast,Real.rpow_one,one_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)] at hu
  have ht : (auxU k (seq i))^100 ≤ seq i := by exact_mod_cast hu
  refine ⟨ht,fun d hd => ?_⟩
  have hp : 1 ≤ seq i ^ (eD+1) := Nat.one_le_pow _ _ (by omega)
  calc
    _ ≤ seq i * seq i ^ eD + 1 := Nat.add_le_add_right (Nat.mul_le_mul ht hd) 1
    _ = seq i ^ (eD+1) + 1 := by rw [pow_succ,mul_comm]
    _ ≤ seq i ^ (eD+1) * 2 := by omega
    _ ≤ seq i ^ (eD+2) := by rw [pow_succ]; exact Nat.mul_le_mul_left _ hm

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem chosenResidualFinish {row col : J → I} {r : ℕ}
    {f : MvPolynomial (MarkIndex I J) ℚ} {a : MarkIndex I J → ℤ}
    {p : ℕ} [Fact p.Prime] {x : MarkParam I J → ℚ_[p]} {U : Matrix (Fin 2) (Fin 2) ℂ}
    {W : ℕ → Submodule ℂ (MarkPower I J r)} {Φ : MarkPower I J r →L[ℂ] ℂ}
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) (k eD : ℕ)
    (run : ∀ᶠ i in atTop, ∃ d : ℕ, d ≤ seq i ^ eD ∧
      ((auxU k (seq i))^100*d+1 ≤ seq i ^ (eD+2) →
        ReceivingBatch row col r f a p x U (W i) Φ (((2:ℝ)^((seq i)^4))⁻¹) ((auxU k (seq i))^100) d)) :
    ∀ᶠ i in atTop, ∃ t b : ℕ, t ≤ seq i ^ 1 ∧ b ≤ seq i ^ eD ∧
      ReceivingBatch row col r f a p x U (W i) Φ (((2:ℝ)^((seq i)^4))⁻¹) t b := by
  filter_upwards [chosenResidualSize scale k eD,run] with i sz hr
  obtain ⟨d,hd,hb⟩ := hr
  exact ⟨_,d,by simpa using sz.1,hd,hb (sz.2 d hd)⟩
#print axioms chosenResidualFinish
end Q484.Height
