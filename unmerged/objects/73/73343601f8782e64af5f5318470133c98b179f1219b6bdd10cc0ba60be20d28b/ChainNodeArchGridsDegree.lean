import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.HeightFull.MarkedArchExpProject
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
theorem archDegree {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂) :
    M.E.degree = 1 := by
  obtain ⟨a,ha⟩ : ∃ a, D.projC a ≠ 0 := by
    by_contra! h
    have hi := (markedArchPeriods D.periods D.Λ D.eq D.projC D.onto D.exactness).1
    obtain ⟨k,hk⟩ := (D.exactness (D.Λ (1,0) / 2)).mp (h _)
    have eq : k + k = (1,0) := hi (by rw [map_add,hk]; ring)
    have he : k.1 + k.1 = 1 := congrArg Prod.fst eq
    omega
  have hv (b : ℂ) : D.expV (0,b) =
      vectorPairMap M.E (algebraMap K ℂ) (fun _ => M.c) b := by
    have he := D.ch a b ha
    rw [show (a,b + D.ζ a) = (a,0 + D.ζ a) + ((0,b) : ℂ × ℂ) by
      ext <;> simp [add_comm],map_add,D.ch a 0 ha,map_zero,add_zero] at he
    exact add_left_cancel he
  have constant (v : Fin M.E.degree → ℂ) (i j : Fin M.E.degree) : v i = v j := by
    obtain ⟨⟨z,w⟩,hw⟩ := D.lift (M.E.ambientKernel ℂ v)
    have hz : D.projC z = 0 := by
      rw [← markedArchExpProject M.E M.e M.s M.hs M.c g₂ D z w,hw]
      apply (M.E.exactness _ _).mpr
      exact ⟨fun k => (Scheme.ΓSpecIso (.of ℂ)).inv (v k),rfl⟩
    obtain ⟨k,rfl⟩ := (D.exactness z).mp hz
    have hh : M.E.ambientKernel ℂ v = M.E.ambientKernel ℂ
        (fun _ => algebraMap K ℂ M.c * (w - D.quasi k)) := by
      rw [← hw, show (D.Λ k,w) = (D.Λ k,D.quasi k) + ((0,w - D.quasi k) : ℂ × ℂ) by
        ext <;> simp [add_comm], map_add,D.periodV,zero_add,hv]
      rfl
    have eq := ambientKernel_injective M.E hh
    exact (congrFun eq i).trans (congrFun eq j).symm
  have pos := M.k.isLt
  by_contra h
  have he := constant (fun i => if i.val = 0 then 0 else 1) ⟨0,by omega⟩ ⟨1,by omega⟩
  simp at he
#print axioms archDegree
end Q484.JointCrystal.ManyNodeVectorModel

