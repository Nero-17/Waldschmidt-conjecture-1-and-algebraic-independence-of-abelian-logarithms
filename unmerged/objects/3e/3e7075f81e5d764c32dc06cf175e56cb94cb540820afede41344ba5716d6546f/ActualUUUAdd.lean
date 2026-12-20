import Q484.HeightFull.ActualUUUSeparate
import Q484.HeightFull.ActualPolarAssoc
import Q484.HeightFull.ActualVectorAtlasGlue
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {X : Over (Spec (.of K))}
variable {U : A.variety.left.Opens} {i : 𝔸(Unit; U.toScheme) ⟶ X.left}
  {uniform : ℂ → A.pointsOver ℂ} {m : X ⊗ X ⟶ X}
  {S P Y : ℂ → ℂ}

theorem actualUUUExistsMem (π : X ⟶ A.variety)
    (sq : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π.left)
    {x : Over.mk (fieldSpecMap K ℂ) ⟶ X} {u : ℂ}
    (hp : (uniform u).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U)
    (base : x ≫ π = (uniform u).toMul) :
    ∃ a, readU (A:=A) (X:=X) U i uniform x u a := by
  apply actualUUUExists π.left sq (vectorOpenPoint A U (uniform u) hp).left
  · exact congrArg CommaMorphism.left (vectorOpenPoint_fac A U (uniform u) hp)
  · exact congrArg CommaMorphism.left base

theorem actualUUUAdd
    (law : ∀ (x y : Over.mk (fieldSpecMap K ℂ) ⟶ X) (u v : ℂ)
      (p q : Spec (.of ℂ) ⟶ U.toScheme) (a b : Γ(Spec (.of ℂ),⊤)),
      p ≫ U.ι = (uniform u).toMul.left → q ≫ U.ι = (uniform v).toMul.left →
      homOfVector p (fun _ : Unit => a) ≫ i = x.left →
      homOfVector q (fun _ : Unit => b) ≫ i = y.left →
      S u ≠ 0 → S v ≠ 0 → S (u+v) ≠ 0 → P u ≠ P v →
      ∃ (L : Scheme.{0}) (t : Spec (.of ℂ) ⟶ L) (r : L ⟶ U.toScheme)
        (c d z : Γ(L,⊤)),
        (t ≫ r) ≫ U.ι = (uniform (u+v)).toMul.left ∧
        t.appTop c = a ∧ t.appTop d = b ∧
        picGeoComplexRing (t.appTop z) = -coverSlope P Y u v ∧
        t ≫ homOfVector r (fun _ : Unit => c+d+z) ≫ i = (plus m x y).left)
    {x y : Over.mk (fieldSpecMap K ℂ) ⟶ X} {u v a b : ℂ}
    (hx : readU (A:=A) (X:=X) U i uniform x u a)
    (hy : readU (A:=A) (X:=X) U i uniform y v b)
    (hu : S u ≠ 0) (hv : S v ≠ 0) (hs : S (u+v) ≠ 0) (ne : P u ≠ P v) :
    readU (A:=A) (X:=X) U i uniform (plus m x y) (u+v) (a+b-coverSlope P Y u v) := by
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  obtain ⟨L,t,r,c,d,z,hr,hc,hd,hz,out⟩ :=
    law x y u v p q _ _ hp hq hx hy hu hv hs ne
  refine ⟨t ≫ r,hr,?_⟩
  have h : picGeoComplexRing.symm (a+b-coverSlope P Y u v) = t.appTop (c+d+z) := by
    apply picGeoComplexRing.injective
    rw [picGeoComplexRing.apply_symm_apply,map_add,map_add,map_add,hc,hd,map_add,
      picGeoComplexRing.apply_symm_apply,picGeoComplexRing.apply_symm_apply,hz,sub_eq_add_neg]
  rw [← Category.assoc,pullCoord] at out
  rw [h]
  exact out

#print axioms actualUUUExistsMem
#print axioms actualUUUAdd
end Q484.HeightFull

