import Q484.Spectral.IncidentProduct
import Q484.Spectral.StationH
import Q484.Spectral.StationEmbedding
import Q484.Tensor.ProbeNormalSupport

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 1600000
theorem normal_insert_units {s d t : ℕ} (G : OrdinarySystem (ExtendedSites s))
    (V : SiteTensor s d t) :
    G.placed Sum.inl (siteBasis s d t) V = G.value (extendedBasis s d t) (extendTensor V) := by
  let read : ∀ i : ExtendedSites s,
      incidenceBasis Sum.inl (siteBasis s d t) i → extendedBasis s d t i
    | .inl j => fun x => x ⟨j,rfl⟩
    | .inr _ => fun _ => ()
  unfold OrdinarySystem.placed
  let I := incidenceBasis (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t)
  suffices h : ∀ F : ∀ i, Fintype (I i),
      @OrdinarySystem.value _ _ G I F (incidenceTensor Sum.inl (siteBasis s d t) V) =
        G.value (extendedBasis s d t) (extendTensor V) from h _
  intro F
  letI : ∀ i, Fintype (incidenceBasis (Sum.inl : ChainSites s → ExtendedSites s) (siteBasis s d t) i) := F
  apply le_antisymm
  · exact G.pullback_le (D := incidenceBasis Sum.inl (siteBasis s d t))
      (E := extendedBasis s d t) read (extendTensor V)
  · exact G.pullback_le (D := extendedBasis s d t)
      (E := incidenceBasis Sum.inl (siteBasis s d t))
      (incidenceRead Sum.inl (siteBasis s d t) (E := extendedBasis s d t) (fun _ x => x))
      (incidenceTensor Sum.inl (siteBasis s d t) V)

theorem normal_extended_price {s d t : ℕ} {U a b : ℝ} {cost : ProbeGlobalCost}
    {G : OrdinarySystem (ChainSites s)} {E : OrdinarySystem (ExtendedSites s)}
    (small : ProbeNormal cost (chainPosition s U) G a)
    (full : ProbeNormal cost (extendedPosition s U) E b) (V : SiteTensor s d t) :
    a * (log (G.value (siteBasis s d t) V) / log 2) =
      b * (log (E.value (extendedBasis s d t) (extendTensor V)) / log 2) := by
  rw [← normal_insert_units]
  by_cases hV : V = 0
  · subst V
    rw [probePlacedZero, G.zero, log_zero, zero_div, mul_zero, mul_zero]
  exact (small.value (siteBasis s d t) V hV).symm.trans
    (full.placed Sum.inl (siteBasis s d t) V hV)

#print axioms normal_insert_units
#print axioms normal_extended_price
end Q484.Unnumbered20

