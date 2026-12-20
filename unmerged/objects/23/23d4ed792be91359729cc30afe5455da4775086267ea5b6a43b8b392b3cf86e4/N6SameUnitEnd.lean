import Q484.HeightFull.N6InfinityPivot
import Q484.HeightFull.PicMilneCurve
import Q484.HeightFull.VectorPlaneOneToOne
import Q484.HeightFull.VectorCubicValue
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart Q484.Height Q484.Curve
open scoped CategoryTheory.MonObj Classical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option maxHeartbeats 500000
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
  let liftPoint (z : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) : A.pointsOver K :=
    Additive.ofMul (Over.homMk z.left (by rw [Over.w]; exact self.symm) :
      Over.mk (fieldSpecMap K K) ⟶ A.variety)
  obtain ⟨hx,ex⟩ := n6InfinityPivot (A:=A) _ _ e he image (liftPoint x) org
  obtain ⟨hy',ey⟩ := n6InfinityPivot (A:=A) _ _ e he image (liftPoint y) hy
  have eq := vectorPlaneOneToOne (A:=A) (F:=K) e he 1 (liftPoint x) (liftPoint y) hx hy' (ex.trans ey.symm)
  exact Over.OverMorphism.ext (congrArg (fun z : A.pointsOver K => z.toMul.left) eq)

variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K}

theorem n6SameUnitEnd     (g₂ g₃ : K)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (org : ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety).left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3))
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (ho : ActionJinOrigin jin)
    (i : A.variety ≅ jin.X) (hi : i.hom.left ≫ jin.i = e) :
    (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety) ≫ i.hom = 1 := by
  let σ : K →+* ℂ := (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  letI := NormedField.induced K ℂ σ σ.injective
  let x : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety := 1
  let y : Over.mk (𝟙 (Spec (.of K))) ⟶ A.variety :=
    (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ jin.X) ≫ i.inv
  have hy : (y.left ≫ e) (⊥ : PrimeSpectrum K) ∉ U K (2 : Fin 3) := by
    rw [← hi,← Category.assoc]
    change ((y ≫ i.hom).left ≫ jin.i) _ ∉ _
    simp only [y,Category.assoc,Iso.inv_hom_id,Category.comp_id]
    exact ho
  have xy := n6UnitEndsEqual (A:=A) _ _ e he image x y org hy
  change x ≫ i.hom = _
  rw [xy]
  simp only [y,Category.assoc,Iso.inv_hom_id,Category.comp_id]
#print axioms n6SameUnitEnd
end Q484.HeightFull








