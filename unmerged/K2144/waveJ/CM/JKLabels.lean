import DivActual

namespace Q484.JointCrystal

theorem cm_torsion_of_labels {E F T : Type*} [AddCommGroup E] [AddCommGroup F]
    [Finite T] (j : E →+ F) (inj : Function.Injective j) (n : ℕ)
    (left : {x : E // n • x = 0} ≃ T)
    (right : {y : F // n • y = 0} ≃ T) :
    ∀ t : F, n • t = 0 → ∃ s : E, j s = t := by
  let f : {x : E // n • x = 0} → {y : F // n • y = 0} :=
    fun z => ⟨j z.val, by rw [← map_nsmul, z.property, map_zero]⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (inj (congrArg Subtype.val h))
  have hi : Function.Injective (fun a : T => right (f (left.symm a))) :=
    right.injective.comp (hf.comp left.symm.injective)
  have hs := Finite.surjective_of_injective hi
  intro t h
  obtain ⟨a, ha⟩ := hs (right ⟨t, h⟩)
  exact ⟨(left.symm a).val, congrArg Subtype.val (right.injective ha)⟩

end Q484.JointCrystal
