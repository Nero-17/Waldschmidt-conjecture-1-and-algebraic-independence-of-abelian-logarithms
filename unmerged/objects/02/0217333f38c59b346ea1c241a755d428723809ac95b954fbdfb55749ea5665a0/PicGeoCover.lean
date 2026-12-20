import Q484.HeightFull.PicGeoValid
import Q484.HeightFull.ActionPolarRingCubic
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
open Q484.Height.IntegralTorus Q484.Height Q484.Height.MarkedUnit
open Q484.AddGraph Q484.Main Q484.Curve Q484.Height.MarkedProjection
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] {C : AbelianVariety K} [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
attribute [local instance] sectionAlgebra

variable (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))

include he image

theorem picGeoPolarChart
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) :
    ∃ s : E → ℂ, picIdealFrame e b (actionPolarOpen e b) s ∧
      PicGeoValid e b (actionPolarOpen e b) s (actionPolarParam e b) ∧
      (∀ x z : Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤), x * actionPolarParam e b = z * actionPolarParam e b → x = z) := by
  let V := actionPolarOpen e b
  let s : E → ℂ := fun y => if y = 0 then 1 else picSourceGenerator C V (actionPolarParam e b) y
  have ho : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V ⊓ V := ⟨origin,origin⟩
  have hs (y : E) (hy : y ≠ 0) (h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) :
      s y = ev (vectorOpenPoint C V y h) (actionPolarParam e b) := by
    unfold s
    rw [if_neg hy,picSourceGenerator,if_neg hy,dif_pos h]
  have hz : s 0 = ev (vectorOpenPoint C _ 0 ho) 1 := by
    unfold s
    rw [if_pos rfl,map_one]
  have hi := actionPolarIdeal e b a (actionPolarRingCubic e a b he image)
  obtain ⟨domain,hn⟩ := regular V le_rfl origin
  letI := domain
  have hn' : actionPolarParam e b ≠ 0 := by
    intro h
    exact hn (by rw [h,map_zero])
  have hm := (mul_one ((vectorOpenLE C (show V ⊓ V ≤ V from inf_le_right)).left.appTop
    (actionPolarParam e b))).symm
  exact ⟨s,Or.inr ⟨actionPolarLe e b,actionPolarParam e b,ho,1,hi,isUnit_one,hm,hz,hs⟩,
    ⟨hs,Or.inr ⟨actionPolarLe e b,hi,ho,1,isUnit_one,hm,hz⟩⟩,
    fun _ _ h => mul_right_cancel₀ hn' h⟩

theorem picGeoCover
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) (y : C.variety.left) :
    ∃ (V : C.variety.left.Opens) (s : E → ℂ) (f : Γ((vectorOpen C V).left, ⊤)),
      y ∈ V ∧ picIdealFrame e b V s ∧ PicGeoValid e b V s f ∧
      (∀ x z : Γ((vectorOpen C V).left, ⊤), x * f = z * f → x = z) := by
  by_cases hy : y ∈ actionPolarAway C 0
  · exact ⟨actionPolarAway C 0,fun _ => 1,1,hy,Or.inl ⟨rfl,fun _ _ => rfl⟩,
      ⟨fun z _ hz => (map_one (ev (vectorOpenPoint C (actionPolarAway C 0) z hz))).symm,
        Or.inl ⟨rfl,rfl⟩⟩,by simp⟩
  obtain ⟨s,hs,hv,hr⟩ := picGeoPolarChart e a b he image origin regular
  have hm := actionPolarAwayMiss C 0 y hy
  rw [map_zero] at hm
  exact ⟨actionPolarOpen e b,s,actionPolarParam e b,hm.symm ▸ origin,hs,hv,hr⟩

theorem picGeoCoverPair
    (origin : (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0) (x : BK) (y : C.variety.left) :
    ∃ (V Z : C.variety.left.Opens) (s t : E → ℂ)
      (f : Γ((vectorOpen C V).left, ⊤)) (g : Γ((vectorOpen C Z).left, ⊤)),
      y ∈ V ∧ (pointTranslation x).left y ∈ Z ∧
      picIdealFrame e b V s ∧ picIdealFrame e b Z t ∧
      PicGeoValid e b V s f ∧ PicGeoValid e b Z t g ∧
      (∀ r q : Γ((vectorOpen C V).left, ⊤), r * f = q * f → r = q) ∧ (∀ r q : Γ((vectorOpen C Z).left, ⊤), r * g = q * g → r = q) := by
  obtain ⟨V,s,f,hy,hs,hf,hr⟩ := picGeoCover e a b he image origin regular y
  obtain ⟨Z,t,g,hz,ht,hg,hq⟩ := picGeoCover e a b he image origin regular ((pointTranslation x).left y)
  exact ⟨V,Z,s,t,f,g,hy,hz,hs,ht,hf,hg,hr,hq⟩

#print axioms actionPolarIdeal
#print axioms PicGeoValid
#print axioms picIdealFrame
#print axioms actionPolarRingCubic
#print picGeoPolarChart
#print axioms picGeoPolarChart
#print axioms picGeoCover
#print axioms picGeoCoverPair
end Q484.HeightFull


