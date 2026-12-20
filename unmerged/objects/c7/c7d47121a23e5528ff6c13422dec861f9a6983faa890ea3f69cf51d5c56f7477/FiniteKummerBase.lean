import Q484.HeightFull.FiniteKummer
namespace Q484.Height
open WeierstrassCurve.Affine
noncomputable section
variable {K L G : Type} [Field K] [Field L] [Algebra K L] [Group G]

private theorem fixing_index (F : IntermediateField K L) [FiniteDimensional K F]
    (f : G →* (L ≃ₐ[K] L)) :
    0 < (F.fixingSubgroup.comap f).index ∧
    (F.fixingSubgroup.comap f).index ≤ Module.finrank K F := by
  classical
  let H := F.fixingSubgroup.comap f
  let r : G ⧸ H → (F →ₐ[K] L) := fun x => (f x.out).toAlgHom.comp F.val
  have hr : Function.Injective r := by
    intro x y e
    have he : (x.out : G ⧸ H) = (y.out : G ⧸ H) := by
      apply QuotientGroup.eq.mpr
      change f (x.out⁻¹ * y.out) ∈ F.fixingSubgroup
      rw [map_mul,map_inv]
      intro a ha
      have eq : f x.out a = f y.out a := DFunLike.congr_fun e ⟨a,ha⟩
      change (f x.out).symm (f y.out a) = a
      rw [← eq,AlgEquiv.symm_apply_apply]
    simpa using he
  letI := Finite.of_injective r hr
  rw [Subgroup.index_eq_card]
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_injective r hr).trans (AlgHom.card_le_finrank _ _ _)⟩

#check AlgHom.card_le_finrank
#check AlgHom.card
#check IntermediateField.mem_fixingSubgroup_iff
#check divisionCocycle
#check divisionCocycle_mul
end
end Q484.Height
