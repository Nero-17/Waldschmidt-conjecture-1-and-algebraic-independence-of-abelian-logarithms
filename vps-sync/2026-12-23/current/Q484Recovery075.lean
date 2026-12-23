import Q484Recovery069
import Q484Recovery077
import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor
import Q484.Spectral.PlaneTrivial
import JActualAppPositiveSum
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2000000

theorem recovery075 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (Q : OrdinarySystem (ExtendedSites s))
    (cost : ℕ → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (last : Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (cost s * log 2 / a))
    (step : ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a))
    (terminal : ℝ) (middle : Fin s → ℝ)
    (hlast : cost s ≤ terminal) (hstep : ∀ j : Fin s, cost j.rev.val ≤ middle j)
    (saving : (t : ℝ) * (((∑ j, middle j) + terminal) + γ / 2) ≤ w) :
    Q.value (extendedBasis s d t) (extendTensor (chainOutput M R L)) ≤
      exp ((w - t * γ / 2) * log 2 / a) := by
  have hrev : (∑ j : Fin s, cost j.rev.val) = ∑ j : Fin s, cost j.val := by
    exact Equiv.sum_comp (⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ : Fin s ≃ Fin s)
      (fun j : Fin s => cost j.val)
  have hsum : (∑ i : Fin (s+1), cost i.val) ≤ (∑ j, middle j) + terminal := by
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin s, cost j.val) + cost s ≤ _
    rw [← hrev]
    exact add_le_add (Finset.sum_le_sum (fun j _ => hstep j)) hlast
  apply actualChainExpense29 (t := t) M R L Q cost a w γ ha last step
  exact (mul_le_mul_of_nonneg_left (add_le_add hsum (le_refl (γ / 2))) (Nat.cast_nonneg t)).trans saving
end Q484.Spectral
