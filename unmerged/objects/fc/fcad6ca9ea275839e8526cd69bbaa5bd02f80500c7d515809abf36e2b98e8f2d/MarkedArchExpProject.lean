import Q484.HeightFull.MarkedArchClassical
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open Q484.Height Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {A : AbelianVariety L}

theorem markedArchExpProject (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (c g₂ : L) (data : MarkedArchClassical E e s c g₂) (z w : ℂ) :
    E.project _ (data.expV (z,w)) = data.projC z := by
  have good (a b : ℂ) (ha : data.projC a ≠ 0) :
      E.project _ (data.expV (a,b)) = data.projC a := by
    have h := data.ch a (b - data.ζ a) ha
    rw [sub_add_cancel] at h
    obtain ⟨hy,_⟩ := data.chart a ha
    have hk : E.project _ (vectorPairMap E (algebraMap L ℂ) (fun _ => c) (b - data.ζ a)) = 0 := by
      apply (E.exactness _ _).mpr
      exact ⟨fun _ => (Scheme.ΓSpecIso (.of ℂ)).inv (algebraMap L ℂ c * (b - data.ζ a)),rfl⟩
    rw [h,map_add,hk,add_zero,vectorLocalAtZero_ne E e s _ ha,vectorLocalValue,dif_pos hy]
    exact sectionValueAt_project E e s hs 2 _ _
  by_cases hz : data.projC z = 0
  · by_cases hn : ∃ a, data.projC a ≠ 0
    · obtain ⟨a,ha⟩ := hn
      have ht := good (z + a) (w + 0) (by rw [map_add,hz,zero_add]; exact ha)
      change E.project _ (data.expV ((z,w) + (a,0))) = _ at ht
      rw [map_add,map_add,good a 0 ha,map_add] at ht
      exact add_right_cancel ht
    · obtain ⟨a,ha⟩ := data.onto (E.project _ (data.expV (z,w)))
      exact ha.symm.trans ((not_not.mp fun h => hn ⟨a,h⟩).trans hz.symm)
  exact good z w hz

#print axioms markedArchExpProject
end Q484.HeightFull
