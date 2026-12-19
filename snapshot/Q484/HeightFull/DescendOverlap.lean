import Q484.HeightFull.PicTotalCharts

open CategoryTheory AlgebraicGeometry
namespace Q484.HeightFull

theorem descendOverlap {P S : Scheme.{0}} (p : P ⟶ S) (U V : S.Opens)
    (x : (p ⁻¹ᵁ U).toScheme) (h : ((p ∣_ U) ≫ U.ι) x ∈ Set.range V.ι) :
    x ∈ Set.range (P.homOfLE (show (p ⁻¹ᵁ U) ⊓ (p ⁻¹ᵁ V) ≤ (p ⁻¹ᵁ U) from inf_le_left)) := by
  rw [morphismRestrict_ι] at h
  obtain ⟨y, hy⟩ := h
  have hv : p ((p ⁻¹ᵁ U).ι x) ∈ V := by
    rw [← Scheme.Hom.comp_apply, ← hy]
    exact y.2
  let W : P.Opens := (p ⁻¹ᵁ U) ⊓ (p ⁻¹ᵁ V)
  let z : W.toScheme := ⟨x.1, x.2, hv⟩
  refine ⟨z, ?_⟩
  apply (p ⁻¹ᵁ U).ι.isOpenEmbedding.injective
  exact congrArg (fun f : W.toScheme ⟶ P => f z)
    (Scheme.homOfLE_ι P (show W ≤ p ⁻¹ᵁ U from inf_le_left))

#print axioms descendOverlap
end Q484.HeightFull
