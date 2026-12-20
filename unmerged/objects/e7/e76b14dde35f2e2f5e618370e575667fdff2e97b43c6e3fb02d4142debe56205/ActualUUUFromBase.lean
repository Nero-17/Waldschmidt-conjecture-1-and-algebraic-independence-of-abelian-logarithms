import Q484.HeightFull.ActualUUUAdd
import Q484.HeightFull.ActualVectorAtlasGroupAdd
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace MonoidalCategory
open Q484.Geometry ActualVectorAtlas Q484.Height Q484.HeightGrid
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
  {E : Scheme.{0}} (π : E ⟶ A.variety.left)
local notation "σ" => A.variety.hom
local notation "X₀" => (Over.mk (π ≫ σ))
local notation "T" => (Over.mk (fieldSpecMap K ℂ))
variable {U V : A.variety.left.Opens}
  {i : 𝔸(Unit; U.toScheme) ⟶ E} {j : 𝔸(Unit; V.toScheme) ⟶ E}
  {uniform : ℂ → A.pointsOver ℂ}

theorem actualUUUFromBase
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    {B : (pullback σ σ).Opens} (c : BaseCorrection U V σ B)
    {f g : B.toScheme ⟶ U.toScheme} (hf : c.first = .inl f) (hg : c.secondInput = .inl g)
    (r : B.toScheme ⟶ U.toScheme)
    {L : (pullback (π ≫ σ) (π ≫ σ)).Opens}
    (l : L.toScheme ⟶ B.toScheme) (hl : l ≫ B.ι = L.ι ≫ pairBase π σ)
    (m : X₀ ⊗ X₀ ⟶ X₀)
    (law : ∃ z, Computes i j (pullCorrection π σ (L:=L) c l hl) z ∧
      L.ι ≫ m.left = homOfVector (l ≫ r) (fun _ : Unit => z) ≫ i)
    {x y : T ⟶ X₀} {u v a b s : ℂ}
    (hx : readU (A:=A) (X:=X₀) U i uniform x u a)
    (hy : readU (A:=A) (X:=X₀) U i uniform y v b)
    (t : Spec (.of ℂ) ⟶ L.toScheme)
    (ht : t ≫ L.ι = (CartesianMonoidalCategory.lift x y).left)
    (hr : (t ≫ l ≫ r) ≫ U.ι = (uniform (u+v)).toMul.left)
    (hs : picGeoComplexRing ((t ≫ l).appTop c.value) = -s) :
    readU (A:=A) (X:=X₀) U i uniform (plus m x y) (u+v) (a+b-s) := by
  obtain ⟨z,⟨d,e,hd,he,hz⟩,out⟩ := law
  obtain ⟨p,hp,hx⟩ := hx
  obtain ⟨q,hq,hy⟩ := hy
  simp only [pullCorrection,hf,hg,restrictInput,represented] at hd he hz
  have get {w : L.toScheme ⟶ U.toScheme} {k : Γ(L.toScheme,⊤)}
      {p : Spec (.of ℂ) ⟶ U.toScheme} {a : ℂ}
      (eq : t ≫ homOfVector w (fun _ : Unit => k) ≫ i =
        homOfVector p (fun _ : Unit => picGeoComplexRing.symm a) ≫ i) :
      t.appTop k = picGeoComplexRing.symm a := by
    rw [← Category.assoc,pullCoord] at eq
    have h := congrArg (fun F => F ≫ π) eq
    dsimp only at h
    rw [Category.assoc,Category.assoc,← hi.w,← Category.assoc,← Category.assoc (homOfVector p _),homOfVector_over,homOfVector_over] at h
    rw [(cancel_mono U.ι).mp h] at eq
    exact coord_eq U i π hi p eq
  have ha : t.appTop d = picGeoComplexRing.symm a := by
    apply get (w:=l ≫ f) (p:=p)
    rw [hd,hx,← Category.assoc,ht]
    exact congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_fst x y)
  have hb : t.appTop e = picGeoComplexRing.symm b := by
    apply get (w:=l ≫ g) (p:=q)
    rw [he,hy,← Category.assoc,ht]
    exact congrArg CommaMorphism.left (CartesianMonoidalCategory.lift_snd x y)
  refine ⟨_,hr,?_⟩
  have hv : picGeoComplexRing.symm (a+b-s) = t.appTop z := by
    rw [hz,map_add,map_add,ha,hb,← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop]
    apply picGeoComplexRing.injective
    simp only [map_add,picGeoComplexRing.apply_symm_apply,hs,sub_eq_add_neg]
  rw [hv,← pullCoord,Category.assoc,← out,← Category.assoc,ht]
  rfl

#print axioms actualUUUFromBase
end Q484.HeightFull

