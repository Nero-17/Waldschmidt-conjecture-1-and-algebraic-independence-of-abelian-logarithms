import Q484.HeightFull.PicGeoTransition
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
theorem picGeoTransitionOn
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    {V Z : C.variety.left.Opens} {s t : E → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} {g : Γ((vectorOpen C Z).left, ⊤)}
    (hs : PicGeoValid e b V s f) (ht : PicGeoValid e b Z t g)
    {D : C.variety.left.Opens} (hl : D ≤ V) (hr : D ≤ Z)
    (hd : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ D ∨ D ≤ actionPolarAway C 0)
    (away : ∀ {U : C.variety.left.Opens} {r : E → ℂ} {a : Γ((vectorOpen C U).left, ⊤)},
      PicGeoValid e b U r a → ∀ i : D ≤ U, D ≤ actionPolarAway C 0 →
      IsUnit ((vectorOpenLE C i).left.appTop a)) :
    ∃! u : Γ((vectorOpen C (D)).left, ⊤), IsUnit u ∧
      (vectorOpenLE C hr).left.appTop g =
      (vectorOpenLE C hl).left.appTop f * u := by
  by_cases ha : D ≤ actionPolarAway C 0
  · obtain ⟨x,hx⟩ := away hs hl ha
    obtain ⟨y,hy⟩ := away ht hr ha
    rw [← hx, ← hy]
    refine ⟨↑(x⁻¹ * y), ⟨Units.isUnit _, by simp⟩, ?_⟩
    intro z hz
    calc
      z = (↑(x⁻¹) : Γ((vectorOpen C D).left, ⊤)) * (↑x * z) := by simp
      _ = ↑(x⁻¹ * y) := by rw [← hz.2] <;> rfl
  have hm := hd.resolve_right ha
  have hv : V ≠ actionPolarAway C 0 := fun a => ha (hl.trans a.le)
  have hz : Z ≠ actionPolarAway C 0 := fun a => ha (hr.trans a.le)
  obtain ⟨hV,hf,ho,v,hu,he,_⟩ := hs.2.resolve_left (fun h => hv h.1)
  obtain ⟨hZ,hg,hz',_⟩ := ht.2.resolve_left (fun h => hz h.1)
  have h := picIdealRestrict (vectorOpenLE C hl).left.appTop.hom hf
  have k := picIdealRestrict (vectorOpenLE C hr).left.appTop.hom hg
  rw [picIdealComp, picIdealComp] at h k
  letI := vectorOpenDomain C (D) ⟨⟨_,hm⟩⟩
  have hn : (vectorOpenLE C hl).left.appTop f ≠ 0 := by
    have hi : (D) ⊓ actionPolarOpen e b ≤ V ⊓ actionPolarOpen e b :=
      inf_le_inf hl le_rfl
    have hj : (D) ⊓ actionPolarOpen e b ≤ D := inf_le_left
    obtain ⟨dom,np⟩ := regular (D ⊓ actionPolarOpen e b) inf_le_right ⟨hm,ho.2⟩
    letI := dom
    intro hzero
    have a := congrArg (vectorOpenLE C hj).left.appTop hzero
    have c := congrArg (vectorOpenLE C hi).left.appTop he
    rw [picIdealComp,map_zero] at a
    rw [picIdealComp,map_mul,picIdealComp,a] at c
    exact mul_ne_zero np (hu.map (vectorOpenLE C hi).left.appTop.hom).ne_zero c.symm
  obtain ⟨u,hu',he'⟩ := picIdealUnit hn (h.symm.trans k)
  exact ⟨u,⟨hu',he'⟩,fun _ hw => mul_left_cancel₀ hn (hw.2.symm.trans he')⟩
#print axioms picGeoTransitionOn

theorem picGeoTransitionCocycle {R : Type*} [CommRing R] {x y z a b c : R}
    (unique : ∃! u : R, IsUnit u ∧ z = x * u)
    (ha : IsUnit a ∧ y = x * a) (hb : IsUnit b ∧ z = y * b)
    (hc : IsUnit c ∧ z = x * c) : a * b = c :=
  unique.unique ⟨ha.1.mul hb.1, by rw [hb.2,ha.2,mul_assoc]⟩ hc

theorem picGeoTransitionRestrict {V Z D T : C.variety.left.Opens}
    (hl : D ≤ V) (hr : D ≤ Z) (i : T ≤ D)
    {f : Γ((vectorOpen C V).left, ⊤)} {g : Γ((vectorOpen C Z).left, ⊤)}
    {u : Γ((vectorOpen C D).left, ⊤)}
    (hu : IsUnit u ∧ (vectorOpenLE C hr).left.appTop g =
      (vectorOpenLE C hl).left.appTop f * u) :
    IsUnit ((vectorOpenLE C i).left.appTop u) ∧
      (vectorOpenLE C (i.trans hr)).left.appTop g =
      (vectorOpenLE C (i.trans hl)).left.appTop f * (vectorOpenLE C i).left.appTop u := by
  refine ⟨hu.1.map (vectorOpenLE C i).left.appTop.hom, ?_⟩
  have a := congrArg (vectorOpenLE C i).left.appTop hu.2
  rw [picIdealComp,map_mul,picIdealComp] at a
  exact a
#print axioms picGeoTransitionRestrict
#print axioms picGeoTransitionCocycle
theorem picGeoTransitionCover {V : C.variety.left.Opens} {s : E → ℂ}
    {f : Γ((vectorOpen C V).left, ⊤)} (hs : PicGeoValid e b V s f) :
    (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ∨ V ≤ actionPolarAway C 0 := by
  rcases hs.2 with ⟨h,_⟩ | ⟨_,_,ho,_⟩
  · exact Or.inr h.le
  · exact Or.inl ho.1

theorem picGeoTransitionMeet {V Z : C.variety.left.Opens}
    (hv : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ∨ V ≤ actionPolarAway C 0)
    (hz : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ Z ∨ Z ≤ actionPolarAway C 0) :
    (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ⊓ Z ∨ V ⊓ Z ≤ actionPolarAway C 0 := by
  rcases hv with h | h
  · rcases hz with k | k
    · exact Or.inl ⟨h,k⟩
    · exact Or.inr (inf_le_right.trans k)
  · exact Or.inr (inf_le_left.trans h)
#print axioms picGeoTransitionCover
#print axioms picGeoTransitionMeet
end Q484.HeightFull


