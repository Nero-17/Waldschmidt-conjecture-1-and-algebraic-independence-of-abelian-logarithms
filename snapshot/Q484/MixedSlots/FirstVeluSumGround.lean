import Q484.MixedSlots.ThreeShiftCoords

namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.JointCrystal Q484.ChartPhysical Q484.Mixed Q484.Crystal
open WeierstrassCurve.Affine
attribute [local instance] weierstrassAction

theorem firstVeluSumGround {F L : Type} [Field F] [Field L] [Algebra F L]
    [IsGalois F L] [DecidableEq L]
    (E : WeierstrassCurve.Affine F) [E.IsElliptic]
    (H : AddSubgroup (Point (E.baseChange L))) [Fintype H] [DecidableEq H]
    (stable : ∀ (g : L ≃ₐ[F] L) (P : H), g • P.val ∈ H) :
    ∃ S : F, algebraMap F L S =
      ∑ P ∈ Finset.univ.erase (0 : H), affineCoords _ P.val false := by
  let X : H → L := fun P => affineCoords _ P.val false
  have hz : X 0 = 0 := rfl
  have he : (∑ P ∈ Finset.univ.erase (0 : H), X P) = ∑ P, X P := by
    simpa only [hz, add_zero] using
      (Finset.sum_erase_add Finset.univ X (Finset.mem_univ (0 : H)))
  change ∃ S : F, algebraMap F L S = ∑ P ∈ Finset.univ.erase (0 : H), X P
  rw [he]
  apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  let e : H ≃ H :=
    { toFun := fun P => ⟨g • P.val, stable g P⟩
      invFun := fun P => ⟨g⁻¹ • P.val, stable g⁻¹ P⟩
      left_inv := fun P => Subtype.ext (inv_smul_smul g P.val)
      right_inv := fun P => Subtype.ext (smul_inv_smul g P.val) }
  have act (P : Point (E.baseChange L)) :
      g (affineCoords _ P false) = affineCoords _ (g • P) false := by
    cases P with
    | zero => exact map_zero g
    | some x y h => rfl
  rw [map_sum]
  exact (Finset.sum_congr rfl (fun P _ => (show g (X P) = X (e P) from act P.val))).trans
    (Equiv.sum_comp e X)

#print axioms firstVeluSumGround
end Q484.Crystal.NeroFirstCopy
