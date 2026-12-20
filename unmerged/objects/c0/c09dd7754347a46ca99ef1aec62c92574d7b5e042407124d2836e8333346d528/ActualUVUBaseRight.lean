import Q484.HeightFull.ActualPolarLawGeoOdd
import Q484.HeightFull.ActualBostKernelParam
import Q484.HeightFull.ActualUVUTest
import Q484.HeightFull.ActualPolarCoverFiveCases
import Q484.HeightFull.ActualUVUFourLaws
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
local notation "σ" => curve.variety.hom
local notation "μ₀" => (fst curve.variety curve.variety * snd curve.variety curve.variety).left
local notation "O₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
set_option backward.isDefEq.respectTransparency false
local notation "M₀" => ((F₂ ⁻¹ᵁ (V₀) ⊓ F₁ ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

theorem actualUVUBaseRight :
    ∃ (v : (M₀).toScheme ⟶ (V₀).toScheme) (w outM : (M₀).toScheme ⟶ (O₀).toScheme),
      v ≫ (V₀).ι = (M₀).ι ≫ F₂ ∧ w ≫ (O₀).ι = (M₀).ι ≫ F₁ ∧
      outM ≫ (O₀).ι = (M₀).ι ≫ μ₀ := by
  have restrictMap (r : pullback σ σ ⟶ curve.variety.left) (W : curve.variety.left.Opens)
      (hr : (M₀) ≤ r ⁻¹ᵁ W) :
      ∃ f : (M₀).toScheme ⟶ W.toScheme, f ≫ W.ι = (M₀).ι ≫ r := by
    have h : Set.range ((M₀).ι ≫ r) ⊆ Set.range W.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      exact hr (show (M₀).ι x ∈ (M₀) from x.property)
    exact ⟨IsOpenImmersion.lift W.ι _ h,IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨v,hv⟩ := restrictMap F₂ V₀ (le_trans inf_le_left inf_le_left)
  obtain ⟨w,hw⟩ := restrictMap F₁ O₀ (le_trans inf_le_left inf_le_right)
  obtain ⟨outM,houtM⟩ := restrictMap μ₀ O₀ inf_le_right
  exact ⟨v,w,outM,hv,hw,houtM⟩

variable
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : curve.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : curve.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ emb) i hi j)



open Q484.Crystal
include rep in
theorem actualUVUBaseRightChart [IrreducibleSpace curve.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (a : K) (image : Set.range emb = ↑(vectorCubicSet a b))
    (o : Spec (.of K) ⟶ (V₀).toScheme)
    (ho : o ≫ (V₀).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    (h0 : (0 : curve.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ emb ⁻¹ᵁ U K 1)
    (pivot : pivotRatios emb 1 (0 : curve.pointsOver ℂ) h0 = ![0,1,0]) :
    ∃ (Br : (pullback σ σ).Opens) (pr' : Br.toScheme ⟶ (O₀).toScheme)
      (cr : BaseCorrection O₀ V₀ σ Br),
      pr' ≫ (O₀).ι = Br.ι ≫ μ₀ ∧
      (∀ P : curve.pointsOver ℂ, P ≠ 0 → polarPairIn (A:=curve) Br P 0) ∧
      OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A:=curve) (O₀ ⊓ V₀) F₁ F₂)
        (actualUUUSlope (A:=curve) (O₀ ⊓ V₀) F₁ F₂ u) cr (.inl pr') := by
  obtain ⟨v,w,outM,hv,hw,hout⟩ := actualUVUBaseRight emb b
  obtain ⟨Br,p,cr,hp,hfirst,hsecond,_,law,mem⟩ :=
    actualUVUAxis emb a b he image v w hv hw (actualAffinePivotRatio emb 0) (actualAffinePivotRatio emb 1)
  refine ⟨Br,p ≫ outM,cr,?_,?_,?_⟩
  · rw [Category.assoc,hout,← Category.assoc,hp]
  · intro P hP
    obtain ⟨hm,_⟩ := actualPolarLawGeoAffine emb u rep P hP
    let oc := fieldSpecMap K ℂ ≫ o
    let Z := (0 : curve.pointsOver ℂ).toMul
    have hoc : oc ≫ (V₀).ι = Z.left := by
      dsimp only [oc]
      rw [Category.assoc,ho]
      let r : Over.mk (fieldSpecMap K ℂ) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
        Over.homMk (fieldSpecMap K ℂ) (Category.comp_id _)
      exact congrArg (fun t : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety => t.left)
        (show r ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety) = 1 by rw [MonObj.comp_one])
    let j := CartesianMonoidalCategory.lift P.toMul Z
    have j₁ : j.left ≫ F₁ = P.toMul.left :=
      congrArg (fun t : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety => t.left)
        (CartesianMonoidalCategory.lift_fst P.toMul Z)
    have j₂ : j.left ≫ F₂ = Z.left :=
      congrArg (fun t : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety => t.left)
        (CartesianMonoidalCategory.lift_snd P.toMul Z)
    have j₃ : j.left ≫ μ₀ = P.toMul.left := by
      have h : j ≫ (fst curve.variety curve.variety * snd curve.variety curve.variety) = P.toMul := by
        dsimp only [j]
        rw [MonObj.comp_mul,CartesianMonoidalCategory.lift_fst,CartesianMonoidalCategory.lift_snd]
        exact mul_one _
      exact congrArg (fun t : Over.mk (fieldSpecMap K ℂ) ⟶ curve.variety => t.left) h
    have hr : Set.range j.left ⊆ Set.range (M₀).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨x,rfl⟩
      have hx : x = (⊥ : PrimeSpectrum ℂ) :=
        @Subsingleton.elim (PrimeSpectrum ℂ) inferInstance x ⊥
      refine ⟨⟨?_,?_⟩,?_⟩
      · change (j.left ≫ F₂) x ∈ V₀
        rw [j₂,← hoc]
        exact (oc x).property
      · change (j.left ≫ F₁) x ∈ O₀
        rw [j₁,hx]
        exact hm
      · change (j.left ≫ μ₀) x ∈ O₀
        rw [j₃,hx]
        exact hm
    let z := IsOpenImmersion.lift (M₀).ι j.left hr
    have hz : z ≫ (M₀).ι = j.left := IsOpenImmersion.lift_fac _ _ _
    have hvz : z ≫ v = oc := by
      apply (cancel_mono (V₀).ι).mp
      rw [Category.assoc,hv,← Category.assoc,hz,j₂,hoc]
    have hs := actualBostKernelParam emb b o ho h0 pivot
    have hzero : z.appTop (v.appTop (actionPolarParam emb b)) = 0 := by
      rw [← CommRingCat.comp_apply,← Scheme.Hom.comp_appTop,hvz]
      dsimp only [oc]
      rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,hs,map_zero]
    obtain ⟨t,ht⟩ := mem z hzero
    exact ⟨t,ht.trans hz⟩
  · exact actualUVUTest emb b u rep hb cr (p ≫ w) (p ≫ v) (p ≫ outM) hfirst hsecond law μ₀

#print axioms actualUVUBaseRight
#print axioms actualUVUBaseRightChart
end
end Q484.HeightFull.ActualVectorAtlas
