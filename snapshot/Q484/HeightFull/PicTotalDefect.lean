import Q484.HeightFull.PicGeoConstantLiftPower
import Q484.HeightFull.PicTotalRatios
import Q484.HeightFull.PicTotalFrameGraph
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)

    (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    {X : Scheme.{0}}

theorem picDefectTrans {x y z : X ⟶ G.left} {u v : Γ(X, ⊤)ˣ}
    (h : PicGeoRatioSpec E x y u) (h' : PicGeoRatioSpec E y z v) :
    PicGeoRatioSpec E x z (v*u) := by
  intro T p f a ha
  rw [map_mul (picGeoGlueUnit p),mul_assoc]
  exact h' T p f _ (h T p f a ha)

include cover in
theorem picDefectEq {x y : X ⟶ G.left} (h : PicGeoRatioSpec E x y 1) : x = y := by
  apply Scheme.hom_ext_of_forall
  intro t
  obtain ⟨V,ht,_,f,a,ha,_⟩ := picGeoRatioTestLocal E x x cover rfl t
  have hy := h _ V.ι f a ha
  rw [map_one (picGeoGlueUnit V.ι),one_mul] at hy
  exact ⟨V,ht,ha.symm.trans hy⟩

include cover in
theorem picDefectSquare {x y x' y' : X ⟶ G.left} {u v w : Γ(X, ⊤)ˣ}
    (a : PicGeoRatioSpec E x y u) (b : PicGeoRatioSpec E x' y' v)
    (c : PicGeoRatioSpec E x x' w) (d : PicGeoRatioSpec E y y' w) : u = v := by
  have h := picGeoRatioSpecUnique E cover (picDefectTrans E a d) (picDefectTrans E c b)
  rw [mul_comm v w] at h
  exact mul_left_cancel h

theorem picDefectSelf (x : X ⟶ G.left) : PicGeoRatioSpec E x x 1 := by
  intro T p f a h
  rw [map_one (picGeoGlueUnit p),one_mul,h]

#print axioms picDefectTrans
#print axioms picDefectEq
#print axioms picDefectSquare
#print axioms picDefectSelf
end Q484.HeightFull
