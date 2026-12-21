import JYHeightPreimage
import JVHeightCover

open CategoryTheory AlgebraicGeometry Q484.Projection.ProjectiveChart
open Q484.Height.SegreChart

namespace Q484.AddChange

variable {K : Type} [Field K] {n : ℕ} {X : Scheme.{0}}
    (e d : X ⟶ space (Fin n) K)
    (s : X ⟶ space (Fin n × Fin n) K)

/-- The affine chart point and the evaluation kernel refer to the same source point. -/
theorem jointPivotPreimageOfPrime
    {R : (Fin n × Fin n) → Type} [∀ q, CommRing (R q)]
    {L : X → Type} [∀ x, Field (L x)]
    (z : ∀ q (x : X), x ∈ jointPivotOpen e d q → PrimeSpectrum (R q))
    (eval : ∀ q (x : X), x ∈ jointPivotOpen e d q → R q →+* L x)
    (hker : ∀ q x hx, RingHom.ker (eval q x hx) = (z q x hx).asIdeal)
    (hpivot : ∀ q (x : X), x ∈ jointPivotOpen e d q → s x ∈ U K q)
    (hcoord : ∀ q p : Fin n × Fin n, p ≠ q → ∀ (x : X) (hx : x ∈ jointPivotOpen e d q),
      ∃ u v : R q, (s x ∈ U K p ↔ u * v ∉ (z q x hx).asIdeal) ∧
        (e x ∈ U K p.1 ↔ eval q x hx u ≠ 0) ∧
        (d x ∈ U K p.2 ↔ eval q x hx v ≠ 0)) :
    (∀ p, s ⁻¹ᵁ U K p = jointPivotOpen e d p) ∧
    (∀ p r, s ⁻¹ᵁ (U K p ⊓ U K r) = jointPivotOpen e d p ⊓ jointPivotOpen e d r) := by
  have hs : ∀ p, s ⁻¹ᵁ U K p = jointPivotOpen e d p := by
    intro p
    apply jointPivotPreimage e d s p
    intro q x hx
    by_cases h : p = q
    · subst p
      exact ⟨fun _ => hx, fun _ => hpivot q x hx⟩
    obtain ⟨u, v, huv, hu, hv⟩ := hcoord q p h x hx
    rw [huv, hu, hv]
    exact residue_product_basicOpen_iff (z q x hx) (eval q x hx) (hker q x hx) u v
  refine ⟨hs, ?_⟩
  intro p r
  rw [← hs p, ← hs r]
  <;> rfl

end Q484.AddChange
