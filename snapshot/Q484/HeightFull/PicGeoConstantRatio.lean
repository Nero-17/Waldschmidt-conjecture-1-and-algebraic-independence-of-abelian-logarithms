import Q484.HeightFull.PicGeoConstantRatioTest
import Q484.HeightFull.PicGeoConstantUnitGlue
import Q484.HeightFull.PicGeoConstantUnitExt
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    {X Y : Scheme.{0}}

theorem picGeoRatioSpecPre {x y : X ⟶ G.left} {u : Γ(X, ⊤)ˣ}
    (h : PicGeoRatioSpec E x y u) (g : Y ⟶ X) :
    PicGeoRatioSpec E (g ≫ x) (g ≫ y) (picGeoGlueUnit g u) := by
  intro T p f a ha
  have comp : picGeoGlueUnit (p ≫ g) u = picGeoGlueUnit p (picGeoGlueUnit g u) :=
    Units.ext (picGeoGlueUnit_comp g p u)
  rw [← Category.assoc] at ha ⊢
  rw [← comp]
  exact h T (p ≫ g) f a ha

theorem picGeoRatioSpecUnique (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    {x y : X ⟶ G.left} {u v : Γ(X, ⊤)ˣ}
    (h : PicGeoRatioSpec E x y u) (k : PicGeoRatioSpec E x y v) : u = v := by
  apply picGeoConstantUnitExt X (x ≫ G.hom) u v
  intro t
  obtain ⟨V,ht,_,f,a,ha,_⟩ := picGeoRatioTestLocal E x x cover rfl t
  refine ⟨V,ht,?_⟩
  exact mul_right_cancel ((E f).injective (Subtype.ext
    ((h _ V.ι f a ha).trans (k _ V.ι f a ha).symm)))

theorem picGeoConstantRatio
    (enat : ∀ {T V : Scheme.{0}} (g : V ⟶ T) (f : PicFrame (B := B) U T) (a : Γ(T, ⊤)ˣ),
      (E (f.pre g) (picGeoGlueUnit g a)).val = g ≫ (E f a).val)
    (change : ∀ {T : Scheme.{0}} (f g : PicFrame (B := B) U T), f.base = g.base →
      ∃ d : Γ(T, ⊤)ˣ, ∀ a, (E f a).val = (E g (d*a)).val)
    (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    (x y : X ⟶ G.left) (he : x ≫ π.left = y ≫ π.left) :
    ∃! u : Γ(X, ⊤)ˣ, PicGeoRatioSpec E x y u := by
  obtain ⟨u,hu⟩ := picGeoConstantUnitGlue X (x ≫ G.hom) (PicGeoRatioTest E x y)
    (picGeoRatioTestNat E x y enat) (picGeoRatioTestUnique E x y change)
    (picGeoRatioTestLocal E x y cover he)
  have h : PicGeoRatioSpec E x y u := by
    intro T p f a ha
    have hy : (p ≫ y) ≫ π.left = f.base := by
      rw [Category.assoc,← he,← Category.assoc,← ha]
      exact (E f a).property
    obtain ⟨b,hb⟩ := (E f).surjective ⟨p ≫ y,hy⟩
    have eq : (E f b).val = p ≫ y := congrArg Subtype.val hb
    have hz := hu T p (b/a) ⟨f,a,ha,by rw [div_mul_cancel,eq]⟩
    rw [hz,div_mul_cancel,eq]
  exact ⟨u,h,fun _ k => picGeoRatioSpecUnique E cover k h⟩

theorem picGeoConstantRatioNat (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    {x y : X ⟶ G.left} {u : Γ(X, ⊤)ˣ} {v : Γ(Y, ⊤)ˣ}
    (g : Y ⟶ X) (h : PicGeoRatioSpec E x y u)
    (k : PicGeoRatioSpec E (g ≫ x) (g ≫ y) v) :
    v = picGeoGlueUnit g u :=
  picGeoRatioSpecUnique E cover k (picGeoRatioSpecPre E h g)

#print axioms picGeoRatioSpecPre
#print axioms picGeoRatioSpecUnique
#print axioms picGeoConstantRatio
#print axioms picGeoConstantRatioNat
end Q484.HeightFull
