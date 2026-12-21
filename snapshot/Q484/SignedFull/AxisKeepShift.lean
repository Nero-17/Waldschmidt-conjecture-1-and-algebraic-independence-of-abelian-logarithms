import Q484.HeightFull.ChosenJinCommonDelete

namespace Q484.HeightFull
open Finset
open scoped Classical

/-- Transport a common deletion by the actual permutation of grid rows.
Only estimates valid on the whole retained set can use this smaller mask. -/
theorem axisKeepShift {Y U : Type} [Fintype Y] [DecidableEq Y]
    (ok keep center : Y → Prop) (shift : Equiv.Perm Y)
    (valid : ∀ z, ok (shift.symm z) ↔ center z)
    (except : U → Finset Y) (weight : ℕ)
    (bound : ∀ u, (except u).card * weight ≤ Fintype.card Y)
    (good : ∀ u y, y ∉ except u → ok y ∧ keep y)
    (u₀ : U) (Geom : Y → Prop) (geom : ∀ z, center z → Geom z) :
    ∃ bad : Finset Y,
      (∀ u, bad ⊆ except u) ∧
      (bad.image shift).card = bad.card ∧
      (bad.image shift).card * weight ≤ Fintype.card Y ∧
      (∀ z, z ∉ bad.image shift ↔ center z ∧ keep (shift.symm z)) ∧
      (∀ z, z ∉ bad.image shift → Geom z) ∧
      ∀ {Z : Type} [DecidableEq Z] (raw : Y → Z),
        ((bad.image shift).image raw).card * weight ≤ Fintype.card Y ∧
        ∀ z, raw z ∉ (bad.image shift).image raw →
          center z ∧ keep (shift.symm z) ∧ Geom z := by
  obtain ⟨bad,iffGood,sub,_,img⟩ :=
    chosenJinCommonDelete ok keep except weight bound good u₀
  have out (z : Y) : z ∉ bad.image shift ↔ center z ∧ keep (shift.symm z) := by
    rw [← valid z, ← iffGood]
    constructor
    · intro hz hy
      exact hz (mem_image.mpr ⟨shift.symm z,hy,shift.apply_symm_apply z⟩)
    · intro hy hz
      obtain ⟨y,hy',rfl⟩ := mem_image.mp hz
      exact hy (by simpa using hy')
  refine ⟨bad,sub,card_image_of_injective _ shift.injective,(img shift).1,out,
    fun z hz => geom z ((out z).mp hz).1,?_⟩
  intro Z _ raw
  refine ⟨(Nat.mul_le_mul_right weight card_image_le).trans (img shift).1,?_⟩
  intro z hz
  have h := (out z).mp fun hy => hz (mem_image_of_mem raw hy)
  exact ⟨h.1,h.2,geom z h.1⟩

#print axioms axisKeepShift
end Q484.HeightFull
