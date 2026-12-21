import Q484.CrystalFull.Descend72FiniteRootN7

namespace Q484.CrystalFull
open IsLocalRing

theorem descend72BaseNormN7 {A F K : Type*} [CommRing A] [IsLocalRing A]
    [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
    (j : A →+* F) (C : ValuationSubring K) (hC : ∀ x : K, x ∈ C ↔ ‖x‖ ≤ 1)
    (i : A →+* C) [IsLocalHom i] (hi : ∀ a : A, (i a : K) = algebraMap F K (j a)) :
    ∀ a, residue A a = 0 → ‖algebraMap F K (j a)‖ < 1 := by
  intro a ha
  rw [← hi a]
  refine lt_of_le_of_ne ((hC _).mp (i a).property) ?_
  intro he
  have hn : (i a : K) ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at he
    exact zero_ne_one he
  have hinv : (i a : K)⁻¹ ∈ C := by
    rw [hC, norm_inv, he, inv_one]
  have hu : IsUnit (i a) :=
    isUnit_iff_exists_inv.mpr ⟨⟨_, hinv⟩, Subtype.ext (mul_inv_cancel₀ hn)⟩
  exact (residue_ne_zero_iff_isUnit _).mpr (isUnit_of_map_unit i a hu) ha

#print axioms descend72BaseNormN7
end Q484.CrystalFull
