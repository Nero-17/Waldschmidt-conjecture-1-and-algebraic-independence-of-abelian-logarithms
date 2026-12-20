import Q484.HeightFull.ActualBostPointValue
import Q484.HeightFull.ActualVectorAtlasRead
import Q484.HeightFull.ActualVectorAtlasGroupDense
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry ActualVectorAtlas
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Over (Spec (.of K))}
set_option Elab.async false


def readU (U : A.variety.left.Opens) (i : 𝔸(Unit; U.toScheme) ⟶ X.left)
    (uniform : ℂ → A.pointsOver ℂ) (x : Over.mk (fieldSpecMap K ℂ) ⟶ X) (u a : ℂ) : Prop :=
  ∃ p : Spec (.of ℂ) ⟶ U.toScheme, p ≫ U.ι = (uniform u).toMul.left ∧
    homOfVector p (fun _ : Unit => picGeoComplexRing.symm a) ≫ i = x.left

variable {U : A.variety.left.Opens} {i : 𝔸(Unit; U.toScheme) ⟶ X.left}
  {uniform : ℂ → A.pointsOver ℂ} {x y : Over.mk (fieldSpecMap K ℂ) ⟶ X} {u a : ℂ}

theorem actualUUUSeparate (hx : readU (A:=A) (X:=X) U i uniform x u a)
    (hy : readU (A:=A) (X:=X) U i uniform y u a) : x = y := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  have eq := (cancel_mono U.ι).mp (hp.trans hq.symm)
  subst q
  apply Over.OverMorphism.ext
  exact hx.symm.trans hy

theorem actualUUUExists (π : X.left ⟶ A.variety.left)
    (sq : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (p : Spec (.of ℂ) ⟶ U.toScheme) (hp : p ≫ U.ι = (uniform u).toMul.left)
    (base : x.left ≫ π = (uniform u).toMul.left) :
    ∃ a, readU (A:=A) (X:=X) U i uniform x u a := by
  obtain ⟨z,hz⟩ := readChart U π i sq p x.left (hp.trans base.symm)
  refine ⟨picGeoComplexRing z,p,hp,?_⟩
  rw [picGeoComplexRing.symm_apply_apply]
  have h := hz (𝟙 _)
  rw [Category.id_comp,Category.id_comp,Scheme.Hom.id_appTop] at h
  exact h



#print axioms actualUUUSeparate
#print axioms actualUUUExists
end Q484.HeightFull



