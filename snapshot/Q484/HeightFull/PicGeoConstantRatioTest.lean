import Q484.HeightFull.PicTotalFrameChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {B G : Over (Spec (.of K))} [GrpObj B]
    {I : Type*} {U : I → B.left.Opens} {π : G ⟶ B}
    (E : ∀ {T : Scheme.{0}} (f : PicFrame (B := B) U T), Γ(T, ⊤)ˣ ≃ PicGeoPt π.left f.base)
    {X : Scheme.{0}} (x y : X ⟶ G.left)

def PicGeoRatioTest (T : Scheme.{0}) (p : T ⟶ X) (u : Γ(T, ⊤)ˣ) : Prop :=
  ∃ (f : PicFrame (B := B) U T) (a : Γ(T, ⊤)ˣ),
    (E f a).val = p ≫ x ∧ (E f (u*a)).val = p ≫ y

def PicGeoRatioSpec (u : Γ(X, ⊤)ˣ) : Prop :=
  ∀ (T : Scheme.{0}) (p : T ⟶ X) (f : PicFrame (B := B) U T) (a : Γ(T, ⊤)ˣ),
    (E f a).val = p ≫ x → (E f (picGeoGlueUnit p u * a)).val = p ≫ y

theorem picGeoRatioTestNat
    (enat : ∀ {T V : Scheme.{0}} (g : V ⟶ T) (f : PicFrame (B := B) U T) (a : Γ(T, ⊤)ˣ),
      (E (f.pre g) (picGeoGlueUnit g a)).val = g ≫ (E f a).val)
    {T V : Scheme.{0}} (g : V ⟶ T) (p : T ⟶ X) (u : Γ(T, ⊤)ˣ)
    (r : PicGeoRatioTest E x y T p u) : PicGeoRatioTest E x y V (g ≫ p) (picGeoGlueUnit g u) := by
  obtain ⟨f,a,hx,hy⟩ := r
  refine ⟨f.pre g,picGeoGlueUnit g a,?_,?_⟩
  · rw [enat,hx,Category.assoc]
  · rw [← map_mul,enat,hy,Category.assoc]

theorem picGeoRatioTestUnique
    (change : ∀ {T : Scheme.{0}} (f g : PicFrame (B := B) U T), f.base = g.base →
      ∃ d : Γ(T, ⊤)ˣ, ∀ a, (E f a).val = (E g (d*a)).val)
    {T : Scheme.{0}} {p : T ⟶ X} {u v : Γ(T, ⊤)ˣ}
    (r : PicGeoRatioTest E x y T p u) (s : PicGeoRatioTest E x y T p v) : u = v := by
  obtain ⟨f,a,hx,hy⟩ := r
  obtain ⟨g,b,kx,ky⟩ := s
  have h : f.base = g.base := (E f a).property.symm.trans
    ((congrArg (fun z => z ≫ π.left) (hx.trans kx.symm)).trans (E g b).property)
  obtain ⟨d,hd⟩ := change f g h
  have h₁ : d*a = b := (E g).injective (Subtype.ext ((hd a).symm.trans (hx.trans kx.symm)))
  have h₂ : d*(u*a) = v*b :=
    (E g).injective (Subtype.ext ((hd (u*a)).symm.trans (hy.trans ky.symm)))
  rw [mul_left_comm d u a,h₁] at h₂
  exact mul_right_cancel h₂

theorem picGeoRatioTestLocal
    (cover : ∀ t : B.left, ∃ i, t ∈ U i)
    (he : x ≫ π.left = y ≫ π.left) (t : X) :
    ∃ V : X.Opens, t ∈ V ∧ ∃ a : Γ(V.toScheme, ⊤)ˣ, PicGeoRatioTest E x y _ V.ι a := by
  obtain ⟨i,hi⟩ := cover ((x ≫ π.left) t)
  let V := (x ≫ π.left) ⁻¹ᵁ U i
  let f : PicFrame (B := B) U V.toScheme := ⟨i,(x ≫ π.left).resLE (U i) V le_rfl⟩
  have hx : (V.ι ≫ x) ≫ π.left = f.base := by
    rw [Category.assoc]
    exact (Scheme.Hom.resLE_comp_ι (x ≫ π.left) (show V ≤ (x ≫ π.left) ⁻¹ᵁ U i from le_rfl)).symm
  have hy : (V.ι ≫ y) ≫ π.left = f.base := by
    rw [Category.assoc,← he,← Category.assoc,hx]
  obtain ⟨a,ha⟩ := (E f).surjective ⟨V.ι ≫ x,hx⟩
  obtain ⟨b,hb⟩ := (E f).surjective ⟨V.ι ≫ y,hy⟩
  refine ⟨V,hi,b/a,f,a,congrArg Subtype.val ha,?_⟩
  rw [div_mul_cancel,hb]

#print axioms picGeoRatioTestNat
#print axioms picGeoRatioTestUnique
#print axioms picGeoRatioTestLocal
end Q484.HeightFull
