import JPackSevenIntegerRing
import Mathlib
namespace Q484.PackSeven

theorem n7_uniformizer (O : Type) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] :
    ∃ π : O, Irreducible π ∧
      ∀ b : O, b ≠ 0 → ∃ u : Oˣ, ∃ n : ℕ, b = (u : O) * π ^ n := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  refine ⟨π,hπ,?_⟩
  intro b hb
  first
  | exact IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
  | exact IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ hb
  | obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb hπ
    exact ⟨u,n,hu⟩
  | obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hπ hb
    exact ⟨u,n,hu⟩

end Q484.PackSeven
