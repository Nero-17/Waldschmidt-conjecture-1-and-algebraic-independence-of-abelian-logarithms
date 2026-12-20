import Q484.Height.VectorTorsion
namespace Q484.HeightDisk
open Q484.Height
variable {G E K : Type} [AddCommGroup G] [AddCommGroup E] [AddCommGroup K] [Module ℚ K]
theorem vectorDiskLift (π : E →+ G) (surj : Function.Surjective π)
    (b : π.ker ≃+ K) (N : ℕ) (pos : 0 < N) (T : G) (kill : N • T = 0) :
    ∃! R : E, π R = T ∧ N • R = 0 := by
  let i := π.ker.subtype.comp b.symm.toAddMonoidHom
  have inj : Function.Injective i := fun _ _ h => b.symm.injective (Subtype.ext h)
  have ex (z : E) : π z = 0 ↔ ∃ v, i v = z := by
    constructor
    · intro hz
      refine ⟨b ⟨z,hz⟩,?_⟩
      exact congrArg Subtype.val (b.symm_apply_apply ⟨z,hz⟩)
    · rintro ⟨v,rfl⟩
      exact (b.symm v).property
  have bij := torsionProjection_bijective N i π inj surj ex (rational_nsmul_bijective N pos)
  obtain ⟨R,hR⟩ := bij.2 ⟨T,kill⟩
  refine ⟨R.val,⟨congrArg Subtype.val hR,R.property⟩,?_⟩
  intro S hS
  have eq : (⟨S,hS.2⟩ : killedBy N E) = R := bij.1 ((Subtype.ext hS.1).trans hR.symm)
  exact congrArg Subtype.val eq
#print axioms vectorDiskLift
end Q484.HeightDisk
