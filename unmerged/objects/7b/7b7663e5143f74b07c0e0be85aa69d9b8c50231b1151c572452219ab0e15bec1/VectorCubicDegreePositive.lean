import Q484.Geometry.ExtensionDescent
import Q484.HeightFull.VectorSplitAdd
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 900000
variable {K : Type} [Field K] {A : AbelianVariety K}
theorem vectorCubicDegreePositive (E : VectorExtension A) (hu : E.universal)
    (F : VectorExtension A)
    (ns : ∀ s : A.variety ⟶ F.total, IsMonHom s → s ≫ F.projection ≠ 𝟙 A.variety) :
    0 < E.degree := by
  by_contra! hz
  obtain ⟨f,hf,_⟩ := hu F
  have inj (T : Over (Spec (.of K))) (a b : T ⟶ E.total)
      (eq : a ≫ E.projection = b ≫ E.projection) : a = b := by
    have ee : E.project T (Additive.ofMul a - Additive.ofMul b) = 0 := by
      rw [map_sub,sub_eq_zero]
      exact congrArg Additive.ofMul eq
    obtain ⟨v,hv⟩ := (E.exactness T _).mp ee
    have ev : v = 0 := by
      funext i
      exact False.elim ((Nat.not_lt_zero i.val) (lt_of_lt_of_le i.isLt hz))
    rw [ev,map_zero] at hv
    exact Additive.ofMul.injective (sub_eq_zero.mp hv.symm)
  obtain ⟨s,hs⟩ := E.descend_projection f (fun T a b h => by rw [inj T a b h])
  have sec : s ≫ F.projection = 𝟙 A.variety := by
    apply E.projection_cancel
    rw [← Category.assoc,hs,hf.1,Category.comp_id]
  obtain ⟨u,hm,hp⟩ := vectorSplitAdd F s sec
  exact ns u hm hp
#print axioms vectorCubicDegreePositive
end Q484.HeightFull

