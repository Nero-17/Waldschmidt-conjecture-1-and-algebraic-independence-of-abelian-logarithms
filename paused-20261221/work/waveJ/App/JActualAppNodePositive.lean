import JActualAppChainExpense
import Q484.Spectral.StationH
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2000000

theorem actualNodePositive29 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (Q : OrdinarySystem (ExtendedSites s))
    (cost : ℕ → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (last : Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (cost s * log 2 / a))
    (step : ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) 
    (f : ProbeImage) (y : ExtendedSites s → ℝ × ℝ) (hn : ProbeNormal f.cost y Q a)
    (hv : chainOutput (t := t) M R L ≠ 0) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) (chainOutput M R L) ≤
      w - t * γ / 2 := by
  rw [actualChainPlaced29 f y Q a hn _ hv]
  have h := actualChainExpense29 (t := t) M R L Q cost a w γ ha last step saving
  have hone := ordinary_one_le _ (extendTensor_ne_zero hv)
    (Q.value (extendedBasis s d t)) (Q.value (fun _ => Unit)) (Q.mono _ _) Q.unit
  have hl := log_le_log (zero_lt_one.trans_le hone) h
  rw [log_exp, le_div_iff₀ ha, mul_comm _ a] at hl
  rw [← mul_div_assoc, div_le_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))]
  exact hl

#print axioms actualNodePositive29
end Q484.Spectral
