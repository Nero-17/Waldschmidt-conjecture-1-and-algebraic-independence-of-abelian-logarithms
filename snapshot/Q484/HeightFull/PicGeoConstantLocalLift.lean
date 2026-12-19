import Q484.HeightFull.PicGeoConstantRatioTest
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)

include E in
theorem picGeoConstantLocalLift (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    {D : Type} [Finite D] (X : Over (Spec (.of K))) (a : D → (X ⟶ B)) (t : X.left) :
    ∃ V : X.left.Opens, t ∈ V ∧
      ∃ z : D → (Over.mk (V.ι ≫ X.hom) ⟶ G),
        ∀ i, z i ≫ π = (Over.homMk V.ι rfl : Over.mk (V.ι ≫ X.hom) ⟶ X) ≫ a i := by
  choose j hj using fun i : D => cover ((a i).left t)
  let W := fun i : D => (a i).left ⁻¹ᵁ U (j i)
  let V : X.left.Opens := ⟨⋂ i, (W i : Set X.left),
    isOpen_iInter_of_finite (fun i => (W i).isOpen)⟩
  have hV (i : D) : V ≤ W i := Set.iInter_subset (fun k => (W k : Set X.left)) i
  let f := fun i : D => (⟨j i, (a i).left.resLE (U (j i)) V (hV i)⟩ :
    PicFrame (B := B) U V.toScheme)
  have h (i : D) : (E (f i) 1).val ≫ π.left = V.ι ≫ (a i).left :=
    (E (f i) 1).property.trans (Scheme.Hom.resLE_comp_ι (a i).left (hV i))
  have hw (i : D) : (E (f i) 1).val ≫ G.hom = V.ι ≫ X.hom := by
    rw [← Over.w π, ← Category.assoc, h, Category.assoc, Over.w]
  refine ⟨V, Set.mem_iInter.mpr hj, fun i => Over.homMk (E (f i) 1).val (hw i), ?_⟩
  intro i
  apply Over.OverMorphism.ext
  exact h i

#print axioms picGeoConstantLocalLift
end Q484.HeightFull
