import Q484.HeightFull.PicGeoValid
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
attribute [local instance] sectionAlgebra

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
theorem picGeoTransitionPrincipal
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    {V Z : C.variety.left.Opens} {s t : E → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} {g : Γ((vectorOpen C Z).left, ⊤)}
    (hs : PicGeoValid e b V s f) (ht : PicGeoValid e b Z t g)
    (hv : V ≠ actionPolarAway C 0) (hz : Z ≠ actionPolarAway C 0) :
    ∃! u : Γ((vectorOpen C (V ⊓ Z)).left, ⊤), IsUnit u ∧
      (vectorOpenLE C (show V ⊓ Z ≤ Z from inf_le_right)).left.appTop g =
      (vectorOpenLE C (show V ⊓ Z ≤ V from inf_le_left)).left.appTop f * u := by
  obtain ⟨hV,hf,ho,v,hu,he,_⟩ := hs.2.resolve_left (fun h => hv h.1)
  obtain ⟨hZ,hg,hz',_⟩ := ht.2.resolve_left (fun h => hz h.1)
  have hl : V ⊓ Z ≤ V := inf_le_left
  have hr : V ⊓ Z ≤ Z := inf_le_right
  have h := picIdealRestrict (vectorOpenLE C hl).left.appTop.hom hf
  have k := picIdealRestrict (vectorOpenLE C hr).left.appTop.hom hg
  rw [picIdealComp, picIdealComp] at h k
  have hm : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ⊓ Z := ⟨ho.1,hz'.1⟩
  letI := vectorOpenDomain C (V ⊓ Z) ⟨⟨_,hm⟩⟩
  have hn : (vectorOpenLE C hl).left.appTop f ≠ 0 := by
    have hi : (V ⊓ Z) ⊓ actionPolarOpen e b ≤ V ⊓ actionPolarOpen e b :=
      inf_le_inf hl le_rfl
    have hj : (V ⊓ Z) ⊓ actionPolarOpen e b ≤ V ⊓ Z := inf_le_left
    obtain ⟨dom,np⟩ := regular _ inf_le_right ⟨hm,ho.2⟩
    letI := dom
    intro hzero
    have a := congrArg (vectorOpenLE C hj).left.appTop hzero
    have c := congrArg (vectorOpenLE C hi).left.appTop he
    rw [picIdealComp,map_zero] at a
    rw [picIdealComp,map_mul,picIdealComp,a] at c
    exact mul_ne_zero np (hu.map (vectorOpenLE C hi).left.appTop.hom).ne_zero c.symm
  obtain ⟨u,hu',he'⟩ := picIdealUnit hn (h.symm.trans k)
  exact ⟨u,⟨hu',he'⟩,fun _ hw => mul_left_cancel₀ hn (hw.2.symm.trans he')⟩
#print axioms picGeoTransitionPrincipal
end Q484.HeightFull
