import Q484.HeightFull.PicGeoConstantDescend
import Q484.HeightFull.PicGeoConstant
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

theorem picGeoConstantLiftPower {K : Type} [Field K] (C : AbelianVariety K)
    {G : Over (Spec (.of K))} {I : Type*} {U : I → C.variety.left.Opens} {π : G ⟶ C.variety}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := C.variety) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    (cover : ∀ t : C.variety.left, ∃ i, t ∈ U i)
    {D : Type} [Fintype D]
    (u : ∀ Y : Over (Spec (.of K)), (D → (Y ⟶ G)) → Γ(Y.left,⊤)ˣ)
    (nat : ∀ (Y Z : Over (Spec (.of K))) (h : Z ⟶ Y) (x : D → (Y ⟶ G)),
      u Z (fun i => h ≫ x i) = picGeoGlueUnit h.left (u Y x))
    (indep : ∀ (Y : Over (Spec (.of K))) (x y : D → (Y ⟶ G)),
      (∀ i, x i ≫ π = y i ≫ π) → u Y x = u Y y)
    (z : D → (Over.mk (𝟙 (Spec (.of K))) ⟶ G))
    (hz : ∀ i, z i ≫ π = 1) (norm : u _ z = 1)
    (X : Over (Spec (.of K))) (x : D → (X ⟶ G)) : u X x = 1 := by
  have desc (Y : Over (Spec (.of K))) (a : D → (Y ⟶ C.variety)) :
      ∃! r : Γ(Y.left,⊤)ˣ, ∀ (Z : Over (Spec (.of K))) (g : Z ⟶ Y) (y : D → (Z ⟶ G)),
        (∀ i, y i ≫ π = g ≫ a i) → u Z y = picGeoGlueUnit g.left r :=
    picGeoConstantDescend E cover Y a (fun Z _ y _ => u Z y)
      (fun Z W h _ y _ => nat Z W h y)
      (fun Z _ y v hy hv => indep Z y v (fun i => (hy i).trans (hv i).symm))
  choose F hF using fun Y a => (desc Y a).exists
  have fnat (Y Z : Over (Spec (.of K))) (g : Z ⟶ Y) (a : D → (Y ⟶ C.variety)) :
      F Z (fun i => g ≫ a i) = picGeoGlueUnit g.left (F Y a) := by
    apply (desc Z (fun i => g ≫ a i)).unique (hF _ _)
    intro W h y hy
    refine (hF Y a W (h ≫ g) y ?_).trans (Units.ext (picGeoGlueUnit_comp g.left h.left (F Y a)))
    intro i
    rw [Category.assoc]
    exact hy i
  have evalF (Y : Over (Spec (.of K))) (y : D → (Y ⟶ G)) :
      u Y y = F Y (fun i => y i ≫ π) := by
    refine (hF Y (fun i => y i ≫ π) Y (𝟙 Y) y (fun i => (Category.id_comp _).symm)).trans ?_
    apply Units.ext
    change (𝟙 Y.left : Y.left ⟶ Y.left).appTop _ = _
    rw [Scheme.Hom.id_appTop]
    rfl
  rw [evalF, picGeoConstantPower C F fnat]
  have hzero : (fun i => z i ≫ π) = (fun _ : D => 1) := funext hz
  rw [← hzero,← evalF,norm,map_one]

#print axioms picGeoConstantLiftPower
end Q484.HeightFull
