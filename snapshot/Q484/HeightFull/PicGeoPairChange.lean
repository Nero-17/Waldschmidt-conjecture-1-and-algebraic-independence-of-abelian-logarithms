import Q484.HeightFull.PicGeoPointChange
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

theorem picGeoTranslatedEval (x : C.points) (D Z : C.variety.left.Opens)
    (h : D ≤ (pointTranslation x).left ⁻¹ᵁ Z) (a : E)
    (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ D)
    (m : Γ((vectorOpen C Z).left, ⊤)) :
    ev (vectorOpenPoint C D a ha) ((picGeoTranslated (pointTranslation x).left D Z h).appTop m) =
    ev (vectorOpenPoint C Z (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)
      (actionPolarTranslationMem x Z a (h ha))) m := by
  let q := vectorOpenPoint C Z (a + restrictPoints C.variety (fieldPointArrow K ℂ) x)
      (actionPolarTranslationMem x Z a (h ha))
  have he : (vectorOpenPoint C D a ha).left ≫ picGeoTranslated (pointTranslation x).left D Z h =
      q.left := by
    apply (cancel_mono Z.ι).mp
    rw [Category.assoc,picGeoTranslated_fac,← Category.assoc]
    have hd : (vectorOpenPoint C D a ha).left ≫ D.ι = a.toMul.left :=
      congrArg (fun z => z.left) (vectorOpenPoint_fac C D a ha)
    rw [hd]
    exact (congrArg (fun z => z.left) (actionTranslationComplex C x a)).trans
      (congrArg (fun z => z.left) (vectorOpenPoint_fac C Z _ (actionPolarTranslationMem x Z a (h ha)))).symm
  change picGeoComplexRing (((vectorOpenPoint C D a ha).left ≫
    picGeoTranslated (pointTranslation x).left D Z h).appTop m) = _
  rw [he]
  rfl

theorem picGeoPairChange (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    (regular : ∀ V : C.variety.left.Opens, ∀ h : V ≤ actionPolarOpen e b,
      (0 : E).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V →
      IsDomain Γ((vectorOpen C V).left, ⊤) ∧
      (vectorOpenLE C h).left.appTop (actionPolarParam e b) ≠ 0)
    (x : C.points) (i j : PicGeoPair e b x) (L : Over C.variety.left) (a : E)
    (hi : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
    (hj : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ j.W)
    (w : Γ((i.W ⊓ j.W : C.variety.left.Opens).toScheme, ⊤)ˣ)
    {p : 𝔸(Unit; i.W.toScheme) ⟶ L.left} {q : 𝔸(Unit; j.W.toScheme) ⟶ L.left}
    (H : IsPullback (𝔸(Unit; i.W.toScheme) ↘ i.W.toScheme) p i.W.ι L.hom)
    (G : IsPullback (𝔸(Unit; j.W.toScheme) ↘ j.W.toScheme) q j.W.ι L.hom)
    (glue : picGeoGlueSwap i.W j.W w ≫ picGeoGlueFirst j.W i.W ≫ q = picGeoGlueFirst i.W j.W ≫ p)
    (l : Γ((vectorOpen C (i.V ⊓ j.V)).left, ⊤))
    (m : Γ((vectorOpen C (i.Z ⊓ j.Z)).left, ⊤)) (hl : IsUnit l) (hm : IsUnit m)
    (gl : (vectorOpenLE C (show i.V ⊓ j.V ≤ j.V from inf_le_right)).left.appTop j.f =
      (vectorOpenLE C (show i.V ⊓ j.V ≤ i.V from inf_le_left)).left.appTop i.f * l)
    (gm : (vectorOpenLE C (show i.Z ⊓ j.Z ≤ j.Z from inf_le_right)).left.appTop j.g =
      (vectorOpenLE C (show i.Z ⊓ j.Z ≤ i.Z from inf_le_left)).left.appTop i.g * m)
    (hw : w.val * (picGeoTranslated (pointTranslation x).left (i.W ⊓ j.W) (i.Z ⊓ j.Z)
      (fun _ h => ⟨i.k h.1,j.k h.2⟩)).appTop m =
      (vectorOpenLE C (inf_le_inf i.h j.h)).left.appTop l) :
    let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
    ∃ u v : ℂˣ, j.s a = i.s a * u ∧ j.t (a+r) = i.t (a+r) * v ∧
      ∀ z, picGeoPointCoord L a j.W hj (picGeoLocalPullback G) z * (v : ℂ) =
        picGeoPointCoord L a i.W hi (picGeoLocalPullback H) z * (u : ℂ) := by
  let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
  have hs : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.V ⊓ j.V := ⟨i.h hi,j.h hj⟩
  have ht : (a+r).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.Z ⊓ j.Z :=
    ⟨actionPolarTranslationMem x i.Z a (i.k hi),actionPolarTranslationMem x j.Z a (j.k hj)⟩
  refine ⟨(hl.map (ev (vectorOpenPoint C _ a hs))).unit,
    (hm.map (ev (vectorOpenPoint C _ (a+r) ht))).unit,
    picGeoTransitionEval e b regular i.hs j.hs inf_le_left inf_le_right gl a hs,
    picGeoTransitionEval e b regular i.ht j.ht inf_le_left inf_le_right gm (a+r) ht,?_⟩
  intro z
  have h := congrArg (ev (vectorOpenPoint C (i.W ⊓ j.W) a ⟨hi,hj⟩)) hw
  rw [map_mul,picGeoTranslatedEval,picGeoEvalLE] at h
  rw [picGeoPointChange L a i.W j.W hi hj w H G glue z, mul_comm _ (picGeoPointCoord _ _ _ _ _ _),
    mul_assoc]
  exact congrArg (fun y => picGeoPointCoord L a i.W hi (picGeoLocalPullback H) z * y) h
#print axioms picGeoTranslatedEval
#print axioms picGeoPairChange
end Q484.HeightFull
