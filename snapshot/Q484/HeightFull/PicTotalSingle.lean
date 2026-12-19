import Q484.HeightFull.PicTotalRechart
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
theorem picFrameSingle {x y z : T ⟶ G.left} (m : picFrameGraph E k T x y z) :
    (∀ t, picFrameGraph E k T x y t → z = t) ∧
    (∀ t, picFrameGraph E k T x t z → y = t) := by
  have same (t : T ⟶ G.left) := picTriBaseSame (w := t ≫ π.left) (picFrameGraph_base E k m)
  obtain ⟨f,g,h,e,a,b,rfl,rfl,rfl⟩ := m
  have hx := (E f a).property
  have hy := (E g b).property
  have hz := (E h (k f g h e * a * b)).property
  constructor
  · intro t n
    have ht := ((same t).1 (picFrameGraph_base E k n)).symm.trans hz
    obtain ⟨u,v,hu,hv,ht'⟩ := picFrameRechart E k w change shift n f g h e hx hy ht
    have ua : u = a := (E f).injective (Subtype.ext hu)
    have vb : v = b := (E g).injective (Subtype.ext hv)
    subst u
    subst v
    exact ht'
  intro t n
  have ht := ((same t).2 (picFrameGraph_base E k n)).symm.trans hy
  obtain ⟨u,v,hu,hv,ht'⟩ := picFrameRechart E k w change shift n f g h e hx ht hz
  have ua : u = a := (E f).injective (Subtype.ext hu)
  subst u
  have vb : v = b := mul_left_cancel ((E h).injective (Subtype.ext ht'))
  subst v
  exact hv

#print axioms picFrameSingle
end Q484.HeightFull
