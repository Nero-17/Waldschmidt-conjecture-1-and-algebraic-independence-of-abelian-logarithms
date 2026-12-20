import Q484.HeightFull.PicGeoPair
import Q484.HeightFull.PicGeoChange
import Q484.HeightFull.PicGeoPointZero
import Q484.HeightFull.PicGeoPointEval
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
local notation "BK" => schemePoints C.variety (Over.mk (𝟙 (Spec (CommRingCat.of K))))
theorem picGeoTrivNormal
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : BK)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (T : PicGeoTriv e b x L zero)
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W)
    (nz : ∀ i : PicGeoPair e b x, ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W →
      i.s a ≠ 0 ∧ i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) ≠ 0)
    (transition : ∀ (i j : PicGeoPair e b x) (a : E)
        (hi : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
        (hj : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ j.W),
      let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
      ∃ l m : ℂˣ, j.s a = i.s a * l ∧ j.t (a+r) = i.t (a+r) * m ∧
        ∀ z, picGeoPointCoord L a j.W hj (T.localCoord j) z * (m : ℂ) =
          picGeoPointCoord L a i.W hi (T.localCoord i) z * (l : ℂ)) :
    ∃ vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left},
      (∀ a, (vec a 0).val = a.toMul.left ≫ zero) ∧ PicGeoRepresent e b x L zero vec ∧
      ∀ (j : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ j.W)
        (u : ℂ →ₗ[ℂ] ℂ), u (j.s a) =
          picGeoPointCoord L a j.W ha (T.localCoord j) (vec a u) *
            j.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) := by
  classical
  let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
  choose index mem using cover
  let I (a : E) := index (a.toMul.left (⊥ : PrimeSpectrum ℂ))
  have H (a : E) : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (I a).W := mem _
  let src (a : E) := Units.mk0 ((I a).s a) (nz (I a) a (H a)).1
  let tgt (a : E) := Units.mk0 ((I a).t (a+r)) (nz (I a) a (H a)).2
  let vec (a : E) := picGeoVec L a
    (picGeoPointCoord L a (I a).W (H a) (T.localCoord (I a))) (src a) (tgt a)
  have normal (j : PicGeoPair e b x) (a : E) (ha : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ j.W)
      (u : ℂ →ₗ[ℂ] ℂ) : u (j.s a) =
        picGeoPointCoord L a j.W ha (T.localCoord j) (vec a u) * j.t (a+r) := by
    obtain ⟨l,m,h₁,h₂,htc⟩ := transition (I a) j a (H a) ha
    exact picGeoChange L a (I a).W j.W (H a) ha (T.localCoord (I a)) (T.localCoord j)
      (src a) (tgt a) l m (j.s a) (j.t (a+r)) h₁ h₂ htc u
  refine ⟨vec,fun a => picGeoVec_zero L zero a _ (src a) (tgt a)
    (picGeoPointCoord_zero L zero a _ (H a) _ (T.origin (I a))),?_,normal⟩
  apply picGeoAtlas_represent e b x L zero vec
  intro V Z s t f g hf hg hs ht U h k
  let j : PicGeoPair e b x := ⟨V,Z,s,t,f,g,hf,hg,hs,ht,U,h,k⟩
  refine ⟨T.localCoord j,T.origin j,?_⟩
  intro a ha z u he
  have hv := normal j a ha u
  exact hv.trans (congrArg (fun c => c * t (a+r))
    (picGeoPointCoord_eval L a j.W ha (T.localCoord j) z (vec a u) he))
#print axioms picGeoTrivNormal

theorem picGeoTrivRepresent
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K) (x : BK)
    (L : Over C.variety.left) (zero : C.variety.left ⟶ L.left)
    (T : PicGeoTriv e b x L zero)
    (cover : ∀ y : C.variety.left, ∃ i : PicGeoPair e b x, y ∈ i.W)
    (nz : ∀ i : PicGeoPair e b x, ∀ a : E, a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W →
      i.s a ≠ 0 ∧ i.t (a + restrictPoints C.variety (fieldPointArrow K ℂ) x) ≠ 0)
    (transition : ∀ (i j : PicGeoPair e b x) (a : E)
        (hi : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ i.W)
        (hj : a.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ j.W),
      let r := restrictPoints C.variety (fieldPointArrow K ℂ) x
      ∃ l m : ℂˣ, j.s a = i.s a * l ∧ j.t (a+r) = i.t (a+r) * m ∧
        ∀ z, picGeoPointCoord L a j.W hj (T.localCoord j) z * (m : ℂ) =
          picGeoPointCoord L a i.W hi (T.localCoord i) z * (l : ℂ)) :
    ∃ vec : ∀ a : E, (ℂ →ₗ[ℂ] ℂ) ≃ {z : Spec (.of ℂ) ⟶ L.left // z ≫ L.hom = a.toMul.left},
      (∀ a, (vec a 0).val = a.toMul.left ≫ zero) ∧ PicGeoRepresent e b x L zero vec := by
  obtain ⟨vec,hz,rep,_⟩ := picGeoTrivNormal e b x L zero T cover nz transition
  exact ⟨vec,hz,rep⟩
#print axioms picGeoTrivRepresent
end Q484.HeightFull

