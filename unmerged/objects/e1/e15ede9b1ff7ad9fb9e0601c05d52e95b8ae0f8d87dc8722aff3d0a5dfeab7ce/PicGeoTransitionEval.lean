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
theorem picGeoEvalLE {V D : C.variety.left.Opens} (i : D ≤ V)
    (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ D)
    (f : Γ((vectorOpen C V).left, ⊤)) :
    ev (vectorOpenPoint C D a ha) ((vectorOpenLE C i).left.appTop f) =
      ev (vectorOpenPoint C V a (i ha)) f := by
  change ev (vectorOpenPoint C D a ha ≫ vectorOpenLE C i) f = _
  rw [vectorOpenPoint_le]

theorem picGeoTransitionEval
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    {V Z D : C.variety.left.Opens} {s t : E → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} {g : Γ((vectorOpen C Z).left, ⊤)}
    (hs : PicGeoValid e b V s f) (ht : PicGeoValid e b Z t g)
    (hl : D ≤ V) (hr : D ≤ Z) {u : Γ((vectorOpen C D).left, ⊤)}
    (hu : (vectorOpenLE C hr).left.appTop g = (vectorOpenLE C hl).left.appTop f * u)
    (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ D) :
    t a = s a * ev (vectorOpenPoint C D a ha) u := by
  by_cases hn : a ≠ 0
  · have h := congrArg (ev (vectorOpenPoint C D a ha)) hu
    rw [map_mul,picGeoEvalLE,picGeoEvalLE] at h
    rw [ht.1 a hn (hr ha),hs.1 a hn (hl ha)]
    exact h
  have hz := not_ne_iff.mp hn
  subst a
  have away : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ actionPolarAway C 0 := by
    rw [actionPolarAwayMem,map_zero]
    exact fun h => h rfl
  obtain ⟨_,_,ho,v,_,hv,hv0⟩ := hs.2.resolve_left (fun h => away (h.1.le (hl ha)))
  obtain ⟨_,_,_,w,_,hw,hw0⟩ := ht.2.resolve_left (fun h => away (h.1.le (hr ha)))
  have i : D ⊓ actionPolarOpen e b ≤ D := inf_le_left
  have j : D ⊓ actionPolarOpen e b ≤ V ⊓ actionPolarOpen e b := inf_le_inf hl le_rfl
  have k : D ⊓ actionPolarOpen e b ≤ Z ⊓ actionPolarOpen e b := inf_le_inf hr le_rfl
  have hm : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ D ⊓ actionPolarOpen e b :=
    ⟨ha,ho.2⟩
  obtain ⟨dom,np⟩ := regular (D ⊓ actionPolarOpen e b) inf_le_right hm
  letI := dom
  have hv' := congrArg (vectorOpenLE C j).left.appTop hv
  have hw' := congrArg (vectorOpenLE C k).left.appTop hw
  have hu' := congrArg (vectorOpenLE C i).left.appTop hu
  rw [picIdealComp,map_mul,picIdealComp] at hv' hw' hu'
  rw [hw',hv',mul_assoc] at hu'
  have h := congrArg (ev (vectorOpenPoint C _ 0 hm)) (mul_left_cancel₀ np hu')
  rw [map_mul,picGeoEvalLE,picGeoEvalLE,picGeoEvalLE] at h
  rw [hw0,hv0]
  exact h
#print axioms picGeoTransitionEval
end Q484.HeightFull
