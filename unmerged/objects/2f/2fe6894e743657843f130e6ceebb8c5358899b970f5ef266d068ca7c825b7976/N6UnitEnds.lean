import Q484.HeightFull.N6InfinityPivot
import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorPlaneOneToOne
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true
theorem n6UnitEndsEqual {K : Type} [NormedField K] {A : AbelianVariety K}
    (a b : K) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (x y : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety)
    (org : (x.left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (hy : (y.left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3)) : x = y := by
  have self : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
    unfold fieldSpecMap
    change Spec.map (𝟙 (CommRingCat.of K)) = _
    exact Spec.map_id _
  revert x y
  rw [← self]
  intro x y org hy
  obtain ⟨hx,ex⟩ := n6InfinityPivot (A:=A) a b e he image (Additive.ofMul x) org
  obtain ⟨hy',ey⟩ := n6InfinityPivot (A:=A) a b e he image (Additive.ofMul y) hy
  have eq := vectorPlaneOneToOne (A:=A) (F:=K) e he 1 (Additive.ofMul x) (Additive.ofMul y) hx hy' (ex.trans ey.symm)
  exact congrArg Additive.toMul eq
#print axioms n6UnitEndsEqual
end Q484.HeightFull
