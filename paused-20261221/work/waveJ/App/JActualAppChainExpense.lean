import Q484.Spectral.ChainBound
import Q484.Spectral.EndpointFactor
import Q484.Spectral.PlaneTrivial
import JActualAppPositiveSum
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 2000000

theorem actualChainExpense29 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (Q : OrdinarySystem (ExtendedSites s))
    (cost : ℕ → ℝ) (a w γ : ℝ) (ha : 0 < a)
    (last : Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (cost s * log 2 / a))
    (step : ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w) :
    Q.value (extendedBasis s d t) (extendTensor (chainOutput M R L)) ≤
      exp ((w - t * γ / 2) * log 2 / a) := by
  refine chainBound (t := t) M R L
    (fun V => Q.value (extendedBasis s d t) (extendTensor V))
    (Q.value (extendedBasis s d t)) (fun _ => rfl)
    (Q.value (fun i => Fin t × (Fin s ⊕ Bool) → transferInput s d C H i))
    (Q.value (transferInput s d C H)) (Q.mono _ _)
    (Q.mult _ (fun _ => transferInput s d C H)) cost a w γ ha
    (fun _ => Q.nonneg _ _) ?_ last step saving
  exact endpointFactorCost M R L (Q.value (transferInput s d C H)) (Q.value (fun _ => Unit))
    (Q.mono _ _) (Q.unit _ one_ne_zero)

theorem actualChainPlaced29 {s d t : ℕ}
    (f : ProbeImage) (y : ExtendedSites s → ℝ × ℝ)
    (Q : OrdinarySystem (ExtendedSites s)) (a : ℝ) (hn : ProbeNormal f.cost y Q a)
    (V : SiteTensor s d t) (hv : V ≠ 0) :
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) V =
      a * (log (Q.value (extendedBasis s d t) (extendTensor V)) / log 2) := by
  letI : ∀ i : Fin s, Unique (extendedBasis s d t (.inr i)) := fun _ =>
    inferInstanceAs (Unique Unit)
  rw [hn.placed (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t) V hv]
  have he := Q.placed_inl (extendedBasis s d t) V
  exact congrArg (fun z => a * (log z / log 2)) he

#print axioms actualChainExpense29
#print axioms actualChainPlaced29
end Q484.Spectral
