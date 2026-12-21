import Q484.HeightFull.PicGeoConstantLocalLift
import Q484.HeightFull.PicGeoConstantOverGlue
import Q484.HeightFull.PicGeoConstantUnitExt
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)

include E in
theorem picGeoConstantDescend (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    {D : Type} [Finite D] (X : Over (Spec (.of K))) (a : D → (X ⟶ B))
    (u : ∀ (Y : Over (Spec (.of K))) (g : Y ⟶ X) (x : D → (Y ⟶ G)),
      (∀ i, x i ≫ π = g ≫ a i) → Γ(Y.left,⊤)ˣ)
    (nat : ∀ (Y Z : Over (Spec (.of K))) (h : Z ⟶ Y) (g : Y ⟶ X)
      (x : D → (Y ⟶ G)) (hx : ∀ i, x i ≫ π = g ≫ a i),
      u Z (h ≫ g) (fun i => h ≫ x i) (by intro i; rw [Category.assoc,hx,Category.assoc]) =
        picGeoGlueUnit h.left (u Y g x hx))
    (indep : ∀ (Y : Over (Spec (.of K))) (g : Y ⟶ X) (x z : D → (Y ⟶ G))
      (hx : ∀ i, x i ≫ π = g ≫ a i) (hz : ∀ i, z i ≫ π = g ≫ a i),
      u Y g x hx = u Y g z hz) :
    ∃! r : Γ(X.left,⊤)ˣ, ∀ Y g x hx, u Y g x hx = picGeoGlueUnit g.left r := by
  let R := fun (Y : Over (Spec (.of K))) (g : Y ⟶ X) (v : Γ(Y.left,⊤)ˣ) =>
    ∃ (x : D → (Y ⟶ G)) (hx : ∀ i, x i ≫ π = g ≫ a i), u Y g x hx = v
  have hn : ∀ {Y Z : Over (Spec (.of K))} (h : Z ⟶ Y) (g : Y ⟶ X) (v : Γ(Y.left,⊤)ˣ),
      R Y g v → R Z (h ≫ g) (picGeoGlueUnit h.left v) := by
    rintro Y Z h g v ⟨x,hx,rfl⟩
    exact ⟨fun i => h ≫ x i,by intro i; rw [Category.assoc,hx,Category.assoc],nat Y Z h g x hx⟩
  have hu : ∀ {Y : Over (Spec (.of K))} {g : Y ⟶ X} {v w : Γ(Y.left,⊤)ˣ},
      R Y g v → R Y g w → v = w := by
    rintro Y g v w ⟨x,hx,rfl⟩ ⟨z,hz,rfl⟩
    exact indep Y g x z hx hz
  have he : ∀ t : X.left, ∃ V : X.left.Opens, t ∈ V ∧ ∃ v : Γ(V.toScheme,⊤)ˣ,
      R (Over.mk (V.ι ≫ X.hom)) (Over.homMk V.ι rfl) v := by
    intro t
    obtain ⟨V,ht,z,hz⟩ := picGeoConstantLocalLift E cover X a t
    exact ⟨V,ht,_,z,hz,rfl⟩
  obtain ⟨r,hr⟩ := picGeoConstantOverGlue X R hn hu he
  refine ⟨r,fun Y g x hx => (hr Y g _ ⟨x,hx,rfl⟩).symm,?_⟩
  intro s hs
  apply picGeoConstantUnitExt X.left X.hom s r
  intro t
  obtain ⟨V,ht,z,hz⟩ := picGeoConstantLocalLift E cover X a t
  let g : Over.mk (V.ι ≫ X.hom) ⟶ X := Over.homMk V.ι rfl
  exact ⟨V,ht,(hs _ g z hz).symm.trans (hr _ g _ ⟨z,hz,rfl⟩).symm⟩

#print axioms picGeoConstantDescend
end Q484.HeightFull
