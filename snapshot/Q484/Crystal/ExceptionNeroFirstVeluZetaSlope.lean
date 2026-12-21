import Q484.HeightFull.MarkedArchClassical

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluZetaSlope {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    {C : AbelianVariety L} {E : VectorExtension C}
    {e : C.variety.left ⟶ space (Fin 3) L} [IsClosedImmersion e]
    {s : ∀ i, standardObject C e i ⟶ E.total} {c g₂ : L}
    (data : MarkedArchClassical E e s c g₂)
    {H G : Type} [Fintype H] [Zero H] [DecidableEq H] [AddCommGroup G]
    (q : C.pointsOver ℂ →+ G) (shift : H → ℂ)
    (kill : ∀ h, q (data.projC (shift h)) = 0) :
    ∃ slope : C.pointsOver ℂ → ℂ, ∀ z, q (data.projC z) ≠ 0 →
      slope (data.projC z) = ∑ h ∈ Finset.univ.erase (0 : H),
        (data.ζ (z + shift h) - data.ζ z - data.ζ (shift h)) := by
  have quasi (z : ℂ) (hz : data.projC z ≠ 0) (a : ℤ × ℤ) :
      data.ζ (z + data.Λ a) = data.ζ z + data.quasi a := by
    have hp : data.projC (z + data.Λ a) = data.projC z := by
      rw [map_add,(data.exactness _).mpr ⟨a,rfl⟩,add_zero]
    have eq := data.ch (z + data.Λ a) 0 (by rw [hp]; exact hz)
    rw [hp,← data.ch z 0 hz] at eq
    simp only [zero_add] at eq
    apply sub_eq_zero.mp
    apply data.vertical
    rw [show ((0 : ℂ),data.ζ (z + data.Λ a) - (data.ζ z + data.quasi a)) =
      (z + data.Λ a,data.ζ (z + data.Λ a)) - ((z,data.ζ z) + (data.Λ a,data.quasi a)) by
        ext <;> simp, map_sub,map_add,data.periodV,add_zero,eq,sub_self]
  choose lift hl using data.onto
  refine ⟨fun P => ∑ h ∈ Finset.univ.erase (0 : H),
    (data.ζ (lift P + shift h) - data.ζ (lift P) - data.ζ (shift h)),?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := (data.exactness (lift (data.projC z) - z)).mp
    (by rw [map_sub,hl,sub_self])
  have he : lift (data.projC z) = z + data.Λ a := by rw [ha]; ring
  have nz : data.projC z ≠ 0 := fun h => hz (by rw [h,map_zero])
  apply Finset.sum_congr rfl
  intro h _
  have ns : data.projC (z + shift h) ≠ 0 := by
    intro h0
    apply hz
    have eq := congrArg q h0
    rw [map_add,map_add,kill,add_zero,map_zero] at eq
    exact eq
  rw [he,add_right_comm z (data.Λ a) (shift h),quasi _ ns,quasi _ nz]
  ring

#print axioms firstVeluZetaSlope
end Q484.Crystal.NeroFirstCopy
