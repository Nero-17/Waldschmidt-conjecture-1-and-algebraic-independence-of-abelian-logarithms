import Q484.HeightFull.PicTotalReady
import Q484.HeightFull.PicGeoChartUnitChange
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {S T V : Scheme.{0}} {B : Over S} [GrpObj B]

theorem picTriBaseSame {x y z w : T ⟶ B.left} (h : picTriBase B T x y z) :
    (picTriBase B T x y w → z = w) ∧ (picTriBase B T x w z → y = w) := by
  obtain ⟨q,a,b,rfl,rfl,rfl⟩ := h
  constructor
  · intro h'
    have e := picTriBaseMul (X := Over.mk q) (𝟙 T) a b (z := w) (by simpa using h')
    simpa using e.symm
  · intro h'
    have e := picTriBaseDiv (X := Over.mk q) (𝟙 T) a (a*b) (y := w) (by simpa using h')
    simpa using e.symm

structure PicFrame {B : Over S} {I : Type*} (U : I → B.left.Opens) (T : Scheme.{0}) where
  index : I
  lift : T ⟶ (U index).toScheme

namespace PicFrame
variable {I : Type*} {U : I → B.left.Opens}
def base (f : PicFrame (B := B) U T) := f.lift ≫ (U f.index).ι
def pre (u : V ⟶ T) (f : PicFrame (B := B) U T) : PicFrame (B := B) U V :=
  ⟨f.index,u ≫ f.lift⟩

theorem common (f g : PicFrame (B := B) U T) (e : f.base = g.base) :
    ∃ p : T ⟶ (U f.index ⊓ U g.index : B.left.Opens).toScheme,
      p ≫ (U f.index ⊓ U g.index : B.left.Opens).ι = f.base := by
  let W : B.left.Opens := U f.index ⊓ U g.index
  have hr : Set.range f.base ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t,rfl⟩
    change f.base t ∈ U f.index ∧ f.base t ∈ U g.index
    exact ⟨(f.lift t).property,by rw [e]; exact (g.lift t).property⟩
  exact ⟨IsOpenImmersion.lift W.ι f.base hr,IsOpenImmersion.lift_fac _ _ _⟩

def good (f g h : PicFrame (B := B) U T) := picTriBase B T f.base g.base h.base

theorem pull {f g h : PicFrame (B := B) U T} (u : V ⟶ T) (e : good f g h) :
    good (f.pre u) (g.pre u) (h.pre u) := by
  simpa only [good,base,pre,Category.assoc] using picTriBaseNat u _ _ _ e

end PicFrame
#print axioms picTriBaseSame
#print axioms PicFrame.common
#print axioms PicFrame.pull
end Q484.HeightFull
