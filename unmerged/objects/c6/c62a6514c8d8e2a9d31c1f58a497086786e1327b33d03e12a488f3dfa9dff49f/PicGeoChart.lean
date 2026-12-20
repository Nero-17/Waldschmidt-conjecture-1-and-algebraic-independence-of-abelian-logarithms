import Q484.HeightFull.PicGeoIso
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K F] [Algebra K ℂ] [Algebra F ℂ] [IsScalarTower K F ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))

theorem picGeoChart
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (r : E)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (U : C.variety.left.Opens) (p q : E → ℂ)
    (N : PicGeoNat (𝔸(Unit; U.toScheme) ↘ U.toScheme) (pullback.snd L.hom U.ι))
    (hz : (N.ev (𝟙 U.toScheme) ⟨homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0),
          by rw [homOfVector_over]⟩).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero)
    (unit : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U,
      ∀ g : M a →ₗ[ℂ] M (a+r),
      (N.ev (vectorOpenPoint C U a h).left
        ⟨homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1),
          by rw [homOfVector_over]⟩).val ≫ pullback.fst L.hom U.ι = (vec a g).val →
        g ((basis a).symm (p a)) = (basis (a+r)).symm (q (a+r))) :
    ActionPolarHomChart L zero r basis vec U p q := by
  obtain ⟨t,ho,he⟩ := picGeoIso N
  refine ⟨t,ho,?_,?_⟩
  · rw [← Category.assoc, he (f:=𝟙 U.toScheme)
        ⟨homOfVector (𝟙 U.toScheme) (fun _ : Unit => 0), by rw [homOfVector_over]⟩]
    exact hz
  intro a h
  let w := N.ev (vectorOpenPoint C U a h).left
        ⟨homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1),
          by rw [homOfVector_over]⟩
  have hw : w.val ≫ pullback.fst L.hom U.ι ≫ L.hom = a.toMul.left := by
    rw [pullback.condition, ← Category.assoc,w.property]
    exact congrArg (fun z => z.left) (vectorOpenPoint_fac C U a h)
  obtain ⟨g,hg⟩ := (vec a).surjective ⟨w.val ≫ pullback.fst L.hom U.ι, by rw [Category.assoc,hw]⟩
  refine ⟨g,unit a h g (congrArg Subtype.val hg.symm),?_⟩
  rw [← Category.assoc, he (f:=(vectorOpenPoint C U a h).left)
        ⟨homOfVector (vectorOpenPoint C U a h).left (fun _ : Unit => 1),
          by rw [homOfVector_over]⟩]
  exact congrArg Subtype.val hg.symm
#print axioms picGeoChart
end Q484.HeightFull

