import Q484.HeightFull.ActualVectorAtlasInput

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {S X D T : Scheme.{0}} (U V : S.Opens)
local notation "I₀" => (U ⊓ V : S.Opens)

structure Correction (π : X ⟶ S) (f g : D ⟶ X) (B : D.Opens) where
  first : Input U V B.toScheme
  secondInput : Input U V B.toScheme
  first_eq : foot U V first = (B.ι ≫ f) ≫ π
  second_eq : foot U V secondInput = (B.ι ≫ g) ≫ π
  value : Γ(B.toScheme,⊤)

variable {U V} {π : X ⟶ S} {f g : D ⟶ X} {B C : D.Opens}
    (i : 𝔸(Unit; U.toScheme) ⟶ X) (j : 𝔸(Unit; V.toScheme) ⟶ X)

def Computes (c : Correction U V π f g B) (z : Γ(B.toScheme,⊤)) : Prop :=
  ∃ u v : Γ(B.toScheme,⊤),
    represented U V i j c.first u = B.ι ≫ f ∧
    represented U V i j c.secondInput v = B.ι ≫ g ∧ z = u + v + c.value

def Corrects (d : Γ((U ⊓ V : S.Opens).toScheme,⊤))
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme) (out : Γ(T,⊤)) : Prop :=
  ∀ u v : Γ(T,⊤),
    transition U V d (restrictInput U V a c.first) (restrictInput U V b e.first) u →
    transition U V d (restrictInput U V a c.secondInput) (restrictInput U V b e.secondInput) v →
    b.appTop e.value - a.appTop c.value = out - u - v

variable (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
include hi hj

theorem computePatch (c : Correction U V π f g B) :
    ∃ z, Computes i j c z := by
  obtain ⟨u,hu⟩ := readInput U V i j π hi hj c.first _ c.first_eq
  obtain ⟨v,hv⟩ := readInput U V i j π hi hj c.secondInput _ c.second_eq
  exact ⟨_,u,v,hu,hv,rfl⟩




theorem pullDelta (d : Γ((U ⊓ V : S.Opens).toScheme,⊤)) (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (k : D ⟶ X) (p : Input U V B.toScheme) (q : Input U V C.toScheme)
    (hp : foot U V p = (B.ι ≫ k) ≫ π) (hq : foot U V q = (C.ι ≫ k) ≫ π)
    (u : Γ(B.toScheme,⊤)) (v : Γ(C.toScheme,⊤))
    (hu : represented U V i j p u = B.ι ≫ k) (hv : represented U V i j q v = C.ι ≫ k)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme) (h : a ≫ B.ι = b ≫ C.ι) :
    transition U V d (restrictInput U V a p) (restrictInput U V b q) (b.appTop v - a.appTop u) := by
  apply inputDelta U V i j π hi hj d glue
  · rw [represented_foot,represented_foot,hp,hq,← Category.assoc,← Category.assoc a,h]
    simp only [Category.assoc]
  · rw [represented_pre,represented_pre,hu,hv,← Category.assoc,h,Category.assoc]

theorem correctedDelta (d : Γ((U ⊓ V : S.Opens).toScheme,⊤)) (glue : picGeoGlueFirst U V ≫ i = second U V d ≫ j)
    (c : Correction U V π f g B) (e : Correction U V π f g C)
    {z : Γ(B.toScheme,⊤)} {w : Γ(C.toScheme,⊤)}
    (hz : Computes i j c z) (hw : Computes i j e w)
    (a : T ⟶ B.toScheme) (b : T ⟶ C.toScheme) (h : a ≫ B.ι = b ≫ C.ι)
    (out : Γ(T,⊤)) (hc : Corrects d c e a b out) :
    b.appTop w = a.appTop z + out := by
  obtain ⟨u,v,hu,hv,rfl⟩ := hz
  obtain ⟨r,s,hr,hs,rfl⟩ := hw
  have eq := hc _ _
    (pullDelta i j hi hj d glue f _ _ c.first_eq e.first_eq u r hu hr a b h)
    (pullDelta i j hi hj d glue g _ _ c.second_eq e.second_eq v s hv hs a b h)
  simp only [map_add]
  rw [sub_eq_iff_eq_add.mp eq]
  abel

#print axioms correctedDelta
end
end Q484.HeightFull.ActualVectorAtlas
