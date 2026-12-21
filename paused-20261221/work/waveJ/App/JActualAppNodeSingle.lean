import JActualAppNodePositive
import JActualAppNodeZero
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2000000
theorem actualNodeSingle29 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (y : ExtendedSites s → ℝ × ℝ) (Q : OrdinarySystem (ExtendedSites s))
    (cost : ℕ → ℝ) (a w γ : ℝ) (hn : ProbeNormal f.cost y Q a)
    (hb : 0 ≤ w - t * γ / 2)
    (last : 0 < a → Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (cost s * log 2 / a))
    (step : 0 < a → ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) (chainOutput M R L) ≤
      w - t * γ / 2 := by
  by_cases hz : chainOutput (t := t) M R L = 0 ∨ a = 0
  · exact (actualNodeZero29 f hf y Q a hn _ hz).le.trans hb
  have ha := lt_of_le_of_ne hn.nonneg (Ne.symm (fun h => hz (.inr h)))
  exact actualNodePositive29 M R L Q cost a w γ ha (last ha) (step ha) saving f y hn
    (fun h => hz (.inl h))
#print axioms actualNodeSingle29
end Q484.Spectral
