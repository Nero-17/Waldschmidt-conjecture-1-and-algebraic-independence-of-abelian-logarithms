import Q484.Refs25.TorsionFinite
import Q484.Refs25.TorsionCover

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

theorem fw_components {K L : Type} [Field K] [NumberField K]
    [Field L] [CharZero L] [IsAlgClosed L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (k d : ℕ)
    (Y : Set (fwBase A s k)) (hc : IsClosed Y) (hd : topologicalKrullDim Y ≤ d) :
    ∃ (n : ℕ) (W : Fin n → Set (fwBase A s k)) (a : Fin n → ℕ),
      (∀ x, x ∈ Y ↔ ∃ i, x ∈ W i) ∧
      (∀ i, IsClosed (W i) ∧ IsIrreducible (W i) ∧ topologicalKrullDim (W i) = a i) ∧
      (∀ i, a i ≤ d) := by
  letI := fwNoetherian A s k
  exact fw_components_of_noetherian Y d hc hd

end Q484.Local
