import Mathlib

namespace Q484.CrystalFull
open IsLocalRing

theorem descend72NormFiniteAvoid23 {R k G : Type*} [CommRing R] [IsLocalRing R]
    [Field k] [AddGroup G] (ι : ResidueField R →+* k)
    [Fintype (ResidueField R)] (H : AddSubgroup G) [Fintype H]
    (large : Fintype.card H - 1 < Fintype.card (ResidueField R))
    (Y Z : G → k) (zeroZ : ∀ p, Z p = 0 → p = 0)
    (infty : Z 0 = 0) (unit : Y 0 ≠ 0) :
    ∃ β : R, ∀ p ∈ H, ∀ q ∈ H,
      Y (p + q) + ι (residue R β) * Z (p + q) ≠ 0 := by
  classical
  let bad := (Finset.univ.erase (0 : H)).image (fun t : H => -Y t / Z t)
  have small : bad.card < Fintype.card (ResidueField R) := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    exact large
  obtain ⟨b, hb⟩ : ∃ b : ResidueField R, ι b ∉ bad := by
    by_contra! h
    have sub : Finset.univ.image ι ⊆ bad := by
      intro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact h a
    have hle := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ ι.injective, Finset.card_univ] at hle
    exact small.not_ge hle
  obtain ⟨β, hβ⟩ := residue_surjective b
  refine ⟨β, ?_⟩
  intro p hp q hq
  rw [hβ]
  by_cases h : p + q = 0
  · simpa only [h, infty, mul_zero, add_zero] using unit
  have hn : Z (p + q) ≠ 0 := fun hz => h (zeroZ _ hz)
  intro he
  apply hb
  let t : H := ⟨p + q, H.add_mem hp hq⟩
  have ht : t ≠ 0 := fun e => h (congrArg Subtype.val e)
  refine Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩, ?_⟩
  change -Y (p + q) / Z (p + q) = ι b
  apply (div_eq_iff hn).mpr
  exact (eq_neg_of_add_eq_zero_right he).symm

#print axioms descend72NormFiniteAvoid23
end Q484.CrystalFull
