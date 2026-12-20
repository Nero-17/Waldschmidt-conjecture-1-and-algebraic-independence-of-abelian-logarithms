import Q484.HeightFull.ActionSubReduced

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem descendKerLe {X Y Z : Scheme} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsReduced Y] (h : Set.range i = Set.range j) : j.ker ≤ i.ker := by
  rw [← map_bot i, le_map_iff_comap_le, le_bot_iff, ← support_eq_top_iff,
    support_comap, ← top_le_iff]
  intro y _
  apply j.range_subset_ker_support
  rw [← h]
  exact ⟨y,rfl⟩

theorem descendIso {X Y Z : Scheme} (i : Y ⟶ X) (j : Z ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j] [IsReduced Y] [IsReduced Z]
    (h : Set.range i = Set.range j) : ∃ e : Y ≅ Z, e.hom ≫ j = i := by
  let f := IsClosedImmersion.lift j i (descendKerLe i j h)
  let g := IsClosedImmersion.lift i j (descendKerLe j i h.symm)
  have hf : f ≫ j = i := IsClosedImmersion.lift_fac _ _ _
  have hg : g ≫ i = j := IsClosedImmersion.lift_fac _ _ _
  exact ⟨⟨f,g,by rw [← cancel_mono i, Category.assoc, hg, hf, Category.id_comp],
    by rw [← cancel_mono j, Category.assoc, hf, hg, Category.id_comp]⟩,hf⟩

#print axioms descendIso
end Q484.HeightFull
