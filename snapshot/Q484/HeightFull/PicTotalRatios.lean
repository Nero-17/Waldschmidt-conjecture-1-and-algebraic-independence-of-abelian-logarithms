import Q484.HeightFull.PicGeoConstantRatio
import Q484.HeightFull.PicTotalFrameGraph
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    (k : ∀ {T : Scheme.{0}} (f g h : PicFrame (B := B) U T), f.good g h → Γ(T, ⊤)ˣ)
    {X : Scheme.{0}}

theorem picFrameRatioProduct (nat : PicTriNat (picFrameGraph E k))
    (single : ∀ {T : Scheme.{0}} {x y z w : T ⟶ G.left},
      picFrameGraph E k T x y z → picFrameGraph E k T x y w → z = w)
    {x y z x' y' z' : X ⟶ G.left} {u v w : Γ(X, ⊤)ˣ}
    (m : PicTriLocal (picFrameGraph E k) x y z)
    (n : PicTriLocal (picFrameGraph E k) x' y' z')
    (a : PicGeoRatioSpec E x x' u) (b : PicGeoRatioSpec E y y' v)
    (c : PicGeoRatioSpec E z z' w) : w = u*v := by
  apply picGeoConstantUnitExt X (x ≫ G.hom) w (u*v)
  intro t
  obtain ⟨V,ht,f,g,h,e,l,r,hx,hy,hz⟩ := m t
  have hx' := a _ V.ι f l hx
  have hy' := b _ V.ι g r hy
  let d := k f g h e * l * r
  have hz' := c _ V.ι h d hz
  have eq : picFrameGraph E k _ (V.ι ≫ x') (V.ι ≫ y')
      (E h (picGeoGlueUnit V.ι (u*v) * d)).val := by
    refine ⟨f,g,h,e,picGeoGlueUnit V.ι u * l,picGeoGlueUnit V.ι v * r,hx',hy',?_⟩
    refine congrArg (fun s => (E h s).val) ?_
    dsimp only [d]
    rw [map_mul]
    ac_rfl
  have loc : PicTriLocal (picFrameGraph E k) (V.ι ≫ x') (V.ι ≫ y')
      (E h (picGeoGlueUnit V.ι (u*v) * d)).val :=
    fun t => ⟨⊤,by trivial,nat (⊤ : V.toScheme.Opens).ι _ _ _ eq⟩
  have eq' := picTriUnique nat single (picTriPre nat n V.ι) loc
  exact ⟨V,ht,mul_right_cancel ((E h).injective (Subtype.ext (hz'.trans eq')))⟩

#print axioms picFrameRatioProduct
end Q484.HeightFull
