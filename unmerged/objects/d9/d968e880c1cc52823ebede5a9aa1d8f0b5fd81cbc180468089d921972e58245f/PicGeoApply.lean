import Q484.HeightFull.PicGeoChart
import Q484.HeightFull.PicGeoFamily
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

theorem picGeoAffine_vector {S D : Scheme} (f : D ⟶ S) (x : Γ(D, ⊤)) :
    picGeoAffine f ⟨homOfVector f (fun _ : Unit => x), by rw [homOfVector_over]⟩ = x :=
  (picGeoAffine f).apply_symm_apply x

theorem picGeoApply
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left) (r : E)
    {M : E → Type} [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (basis : ∀ a, M a ≃ₗ[ℂ] ℂ)
    (vec : ∀ a : E, (M a →ₗ[ℂ] M (a+r)) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left})
    (U : C.variety.left.Opens) (p q : E → ℂ)
    (P Q : PicGeoLine U.toScheme)
    (R : PicGeoHom (pullback.snd L.hom U.ι) P Q)
    (origin : (R.rep (𝟙 U.toScheme) 0).val ≫ pullback.fst L.hom U.ι = U.ι ≫ zero)
    (specialize : ∀ a : E, ∀ h : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ U,
      let f := (vectorOpenPoint C U a h).left
      ∃ source : P.M f → M a, ∃ target : Q.M f → M (a+r),
        source ((P.b f).symm 1) = (basis a).symm (p a) ∧
        target ((Q.b f).symm 1) = (basis (a+r)).symm (q (a+r)) ∧
        ∀ (u : P.M f →ₗ[Γ(Spec (.of ℂ), ⊤)] Q.M f) (g : M a →ₗ[ℂ] M (a+r)),
          (R.rep f u).val ≫ pullback.fst L.hom U.ι = (vec a g).val →
          ∀ v, g (source v) = target (u v)) :
    ActionPolarHomChart L zero r basis vec U p q := by
  apply picGeoChart L zero r basis vec U p q (picGeoNatHom R)
  · simp only [picGeoNatHom,Equiv.trans_apply,picGeoAffine_vector,
        picGeoScale_zero]
    exact origin
  intro a h g hg
  obtain ⟨s,t,hs,ht,hst⟩ := specialize a h
  simp only [picGeoNatHom,Equiv.trans_apply,picGeoAffine_vector] at hg
  rw [← hs, ← ht,hst _ g hg,picGeoScale_eval]

#print axioms picGeoApply
end Q484.HeightFull

