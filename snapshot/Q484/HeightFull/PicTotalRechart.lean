import Q484.HeightFull.PicTotalFrameGraph
import Q484.HeightFull.PicTotalFrameChange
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


    (w : ∀ i l, Γ((U i ⊓ U l : B.left.Opens).toScheme, ⊤)ˣ)
    (change : ∀ {X : Scheme.{0}} (f g : PicFrame (B := B) U X)
      (e : f.base = g.base) (a : Γ(X, ⊤)ˣ),
      (E f a).val = (E g (picFrameDelta w f g e * a)).val)
    (shift : ∀ {X : Scheme.{0}} (f g h p q r : PicFrame (B := B) U X)
      (e : f.good g h) (d : p.good q r) (a : f.base = p.base)
      (b : g.base = q.base) (c : h.base = r.base),
      k p q r d * picFrameDelta w f p a * picFrameDelta w g q b =
        picFrameDelta w h r c * k f g h e)

include change shift in
theorem picFrameRechart {x y z : T ⟶ G.left} (m : picFrameGraph E k T x y z)
    (p q r : PicFrame (B := B) U T) (d : p.good q r)
    (hx : x ≫ π.left = p.base) (hy : y ≫ π.left = q.base) (hz : z ≫ π.left = r.base) :
    ∃ a b : Γ(T, ⊤)ˣ, (E p a).val = x ∧ (E q b).val = y ∧ (E r (k p q r d * a * b)).val = z := by
  obtain ⟨f,g,h,e,a,b,rfl,rfl,rfl⟩ := m
  have ef := (E f a).property.symm.trans hx
  have eg := (E g b).property.symm.trans hy
  have eh := (E h (k f g h e * a * b)).property.symm.trans hz
  refine ⟨picFrameDelta w f p ef * a,picFrameDelta w g q eg * b,
    (change f p ef a).symm,(change g q eg b).symm,?_⟩
  refine Eq.trans ?_ (change h r eh (k f g h e * a * b)).symm
  refine congrArg (fun t => (E r t).val) ?_
  calc
    _ = k p q r d * picFrameDelta w f p ef * picFrameDelta w g q eg * a * b := by ac_rfl
    _ = _ := by rw [shift f g h p q r e d ef eg eh]; ac_rfl

#print axioms picFrameRechart
end Q484.HeightFull
