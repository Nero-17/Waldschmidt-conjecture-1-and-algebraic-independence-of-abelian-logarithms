import Q484.Spectral.StationH
namespace Q484.Spectral
open scoped Classical
theorem actualNodeNonzero29 {s d t : ℕ} (Q : OrdinarySystem (ExtendedSites s))
    (V : SiteTensor s d t) :
    (extendTensor V ≠ 0 ↔ V ≠ 0) ∧
    (Q.value (extendedBasis s d t) (extendTensor V) = 0 ↔ V = 0) := by
  constructor
  · refine ⟨?_, extendTensor_ne_zero⟩
    intro h hv
    subst V
    exact h rfl
  constructor
  · intro hz
    by_contra hv
    have hq := ordinary_one_le (extendTensor V) (extendTensor_ne_zero hv)
      (Q.value (extendedBasis s d t)) (Q.value (fun _ => Unit)) (Q.mono _ _) Q.unit
    rw [hz] at hq
    exact (not_le_of_gt zero_lt_one) hq
  · intro hv
    subst V
    change Q.value (extendedBasis s d t) 0 = 0
    rw [Q.zero]
#print axioms actualNodeNonzero29
end Q484.Spectral
