import Q484.HeightFull.ActualPolarLawSixActualAxis
import Q484.HeightFull.ActualVUUBaseCover
import Q484.HeightFull.ActualVUUBaseDense
import Q484.HeightFull.ActualUVUBaseRight
import Q484.HeightFull.ActualUUVGround
import Q484.HeightFull.ActualPolarLawVVVRealAxis
import Q484.HeightFull.ActualPolarLawVVVReal
import Q484.HeightFull.ActualUVUSixSecant
import Q484.HeightFull.ActualUVUSixCharts
import Q484.HeightFull.ActualPolarLawVVVChart
open NumberField Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open MonoidalCategory CartesianMonoidalCategory SemiCartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull.ActualVectorAtlas
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option quotPrecheck false
set_option maxHeartbeats 13000000
set_option Elab.async false
variable {K : Type} [Field K] [Algebra K ℂ] {curve : AbelianVariety K}
    (emb : curve.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion emb] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : curve.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : curve.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i hi j)



variable {X : Scheme.{0}} (π : X ⟶ curve.variety.left)
local notation "I₀" => ((emb ⁻¹ᵁ U K 2) ⊓ (actionPolarOpen emb b) : curve.variety.left.Opens)
local notation "σ" => curve.variety.hom
local notation "μ₀" => (fst curve.variety curve.variety * snd curve.variety curve.variety).left
local notation "ν₀" => ((𝟙 curve.variety)⁻¹).left
local notation "CP₀" => Over.mk (Q484.Geometry.fieldSpecMap K ℂ)
open Q484.HeightGrid
open Q484.Crystal
set_option Elab.async false
local notation "O₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen emb b)
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ (O₀) ⊓ (pullback.snd σ σ) ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

local notation "U₁" => (emb ⁻¹ᵁ U K 2)
local notation "V₁" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ


local notation "X₀" => (Over.mk (π ≫ σ))
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 5000
include rep in
theorem actualPolarLawInstalledN7 [Smooth π] [Smooth (π ≫ σ)] [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ↘ (emb ⁻¹ᵁ U K 2).toScheme) i (emb ⁻¹ᵁ U K 2).ι π)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen emb b).toScheme) ↘ (actionPolarOpen emb b).toScheme) j (actionPolarOpen emb b).ι π)
    (glue : picGeoGlueFirst (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) ≫ i = second (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) d ≫ j)
    (hcover : (emb ⁻¹ᵁ U K 2) ⊔ (actionPolarOpen emb b) = ⊤) 
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) (ho : o ≫ (actionPolarOpen emb b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    {uniform : ℂ →+ curve.pointsOver ℂ}
    {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ z, S z = 0 ↔ uniform z = 0)
    (aff : ∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z/2) h)
    (a : K) (image : Set.range emb = ↑(vectorCubicSet a b))
    (h0 : (0 : curve.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ emb ⁻¹ᵁ U K 1)
    (pivot : pivotRatios emb 1 (0 : curve.pointsOver ℂ) h0 = ![0,1,0])
    (dense : Dense (U₁ : Set curve.variety.left))
    : ∃ E : VectorExtension curve, E.total = X₀ ∧ E.degree = 1 ∧ HEq E.projection.left π := by
  obtain ⟨L,f,g,h,hl,hf,hg,hh,_⟩ := actualUUVGround emb b u rep hb a he image
  let M : (pullback σ σ).Opens := F₁ ⁻¹ᵁ (V₀) ⊓ F₂ ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)
  obtain ⟨v,w,outM,hv,hw,houtM⟩ := actualVUUBase emb b
  have denseM := actualVUUBaseDense emb b π j hj o ho dense
  obtain ⟨fs,gs,rs,hfs,hgs,hrs,Bs,ps,cs,hps,h₁s,h₂s,chord,out,reach,
    Bu,pu,cu,hpu,axisMem,du,ou,lu,Di,Bi,ki,ci,hDi,coveri,hki,oi,fi,gi,zi,li,ri,install⟩ :=
    actualPolarLawSixActualAxis emb b u rep π hb he d hd i j hi hj glue hcover o ho disc simple onto kernel aff
      a image h0 pivot dense L hl f g h hf hg hh M v w outM hv hw houtM denseM
  obtain ⟨Br,pr',cr,hr,h₂,lr⟩ := actualUVUBaseRightChart emb b u rep hb he a image o ho h0 pivot
  let oc := fieldSpecMap K ℂ ≫ o
  have hoc : oc ≫ (V₀).ι = (1 : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety).left := by
    dsimp only [oc]
    rw [Category.assoc,ho]
    let r : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
      Over.homMk (fieldSpecMap K ℂ) (Category.comp_id _)
    exact congrArg (fun t : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety => t.left)
      (show r ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety) = 1 by rw [MonObj.comp_one])
  have hs : oc.appTop (actionPolarParam emb b) = 0 := by
    simp only [oc, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      actualBostKernelParam emb b o ho h0 pivot, map_zero]
  have h₃ := actualVUUBaseCover emb b (fun Q hQ => by obtain ⟨hm,_⟩ := actualPolarLawGeoAffine emb u rep Q hQ; exact hm)
    oc hoc hs v hv Bu axisMem
  exact install Br pr' cr hr h₂ h₃ lr
#print axioms actualPolarLawInstalledN7
end
end Q484.HeightFull.ActualVectorAtlas

