import Q484.HeightFull.PicTotalFrame
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
variable {S T V : Scheme.{0}} {B : Over S} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens}

variable {G : Over S} {π : G ⟶ B}
    (E : ∀ {X : Scheme.{0}} (f : PicFrame (B := B) U X),
      Γ(X, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    (k : ∀ {X : Scheme.{0}} (f g h : PicFrame (B := B) U X),
      f.good g h → Γ(X, ⊤)ˣ)

def picFrameGraph : PicTri G.left := fun X x y z =>
  ∃ (f g h : PicFrame (B := B) U X) (e : f.good g h) (a b : Γ(X, ⊤)ˣ),
    (E f a).val = x ∧ (E g b).val = y ∧ (E h (k f g h e * a * b)).val = z

theorem picFrameGraph_base {x y z : T ⟶ G.left} (r : picFrameGraph E k T x y z) :
    picTriBase B T (x ≫ π.left) (y ≫ π.left) (z ≫ π.left) := by
  obtain ⟨f,g,h,e,a,b,rfl,rfl,rfl⟩ := r
  rw [(E f a).property,(E g b).property,(E h _).property]
  exact e

theorem picFrameGraph_nat
    (enat : ∀ {X Y : Scheme.{0}} (u : Y ⟶ X) (f : PicFrame (B := B) U X) (a : Γ(X, ⊤)ˣ),
      (E (f.pre u) (picGeoGlueUnit u a)).val = u ≫ (E f a).val)
    (knat : ∀ {X Y : Scheme.{0}} (u : Y ⟶ X) (f g h : PicFrame (B := B) U X)
      (e : f.good g h), k (f.pre u) (g.pre u) (h.pre u) (PicFrame.pull u e) =
        picGeoGlueUnit u (k f g h e)) : PicTriNat (picFrameGraph E k) := by
  intro X Y u x y z r
  obtain ⟨f,g,h,e,a,b,rfl,rfl,rfl⟩ := r
  refine ⟨f.pre u,g.pre u,h.pre u,PicFrame.pull u e,picGeoGlueUnit u a,
    picGeoGlueUnit u b,enat u f a,enat u g b,?_⟩
  refine Eq.trans ?_ (enat u h (k f g h e * a * b))
  refine congrArg (fun d => (E (h.pre u) d).val) ?_
  exact (congrArg (fun d => d * picGeoGlueUnit u a * picGeoGlueUnit u b)
    (knat u f g h e)).trans (by rw [map_mul,map_mul])

#print axioms picFrameGraph_base
#print axioms picFrameGraph_nat
end Q484.HeightFull
