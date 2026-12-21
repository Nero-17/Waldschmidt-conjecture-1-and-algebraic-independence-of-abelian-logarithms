import Q484.HeightFull.ActualUUVInstall
import Q484.HeightFull.ActualUUVInstallShared
import Q484.HeightFull.ActualVectorAtlasGroupPolarData
import Q484.HeightFull.ActualBostKernelParam
import Q484.HeightFull.ActualUUUChartCoord
import Q484.HeightFull.ActualBostKernel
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
set_option maxHeartbeats 5400000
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

set_option backward.isDefEq.respectTransparency false
local notation "U₁" => (emb ⁻¹ᵁ U K 2)
local notation "V₁" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ


abbrev uuvSharedPatch (U V : curve.variety.left.Opens) :=
  Σ B : (pullback σ σ).Opens, (B.toScheme ⟶ V.toScheme) × BaseCorrection U V σ B

include rep in
theorem actualUUVPolarInverse [Smooth π] [LocallyOfFiniteType (π ≫ σ)] [IrreducibleSpace curve.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    (a : K) (he : emb ≫ projection (Fin 3) K = σ)
    (image : Set.range emb = ↑(vectorCubicSet a b))
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ V₁ from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (U₁).toScheme) ⟶ X) (j : 𝔸(Unit; (V₁).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (U₁).toScheme) ↘ (U₁).toScheme) i (U₁).ι π)
    (hj : IsPullback (𝔸(Unit; (V₁).toScheme) ↘ (V₁).toScheme) j (V₁).ι π)
    (o : Spec (.of K) ⟶ (V₁).toScheme)
    (ho : o ≫ (V₁).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    (h0 : (0 : curve.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ emb ⁻¹ᵁ U K 1)
    (pivot : pivotRatios emb 1 (0 : curve.pointsOver ℂ) h0 = ![0,1,0])
    (dense : Dense (U₁ : Set curve.variety.left))
    (L : (pullback σ σ).Opens)
    (hl : (F₁ ⁻¹ᵁ U₁) ⊓ (F₂ ⁻¹ᵁ U₁) ⊓ (μ₀ ⁻¹ᵁ V₁) ≤ L)
    (f g : L.toScheme ⟶ (U₁).toScheme) (h : L.toScheme ⟶ (V₁).toScheme)
    (hf : f ≫ (U₁).ι = L.ι ≫ F₁) (hg : g ≫ (U₁).ι = L.ι ≫ F₂)
    (hh : h ≫ (V₁).ι = L.ι ≫ μ₀) :
    ∃ (D : Γ(L.toScheme,⊤)) (B : (pullback σ σ).Opens)
      (k : B.toScheme ⟶ L.toScheme) (c : BaseCorrection U₁ V₁ σ B),
      (∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop (actionPolarParam emb b)) = 0 → φ D = 1) ∧
      (∀ t : L.toScheme, t ∈ L.toScheme.basicOpen D → L.ι t ∈ B) ∧
      k ≫ L.ι = B.ι ∧ (k ≫ h) ≫ (V₁).ι = B.ι ≫ μ₀ ∧
      c.first = .inl (k ≫ f) ∧ c.secondInput = .inl (k ≫ g) ∧
      (∀ r : (CP₀).left ⟶ B.toScheme, (r ≫ k).appTop (h.appTop (actionPolarParam emb b)) = 0 →
        r.appTop c.value = 0) ∧
      OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A:=curve) I₀ F₁ F₂)
        (actualUUUSlope (A:=curve) I₀ F₁ F₂ u) c (.inr (k ≫ h)) ∧
      (∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q = 0 → polarPairIn (A:=curve) B P Q) ∧
      ∀ {J H : Type} (F : J → (pullback σ σ).Opens) (G : H → (pullback σ σ).Opens)
        (p : ∀ k, (F k).toScheme ⟶ (U₁).toScheme) (q : ∀ k, (G k).toScheme ⟶ (V₁).toScheme)
        (t : ∀ k, BaseCorrection U₁ V₁ σ (F k)) (e : ∀ k, BaseCorrection U₁ V₁ σ (G k))
        (l : H), (⟨G l,q l,e l⟩ : uuvSharedPatch (curve:=curve) U₁ V₁) = ⟨B,k ≫ h,c⟩ →
        PolarInverse emb b u rep π he d hd i j F G p q t e o := by
  obtain ⟨D,B,k,c,unit,basic,hk,out,first,second,zero,law⟩ :=
    actualUUVInstallShared emb b u rep hb a he image L f g h hf hg hh
  have origin : fieldSpecMap K ℂ ≫ o ≫ (V₁).ι = (1 : CP₀ ⟶ curve.variety).left := by
    rw [← Category.assoc]
    exact actualBostKernelOrigin (V₁) o ho (CP₀)
  have hs : (fieldSpecMap K ℂ ≫ o).appTop (actionPolarParam emb b) = 0 := by
    rw [Scheme.Hom.comp_appTop,CommRingCat.comp_apply,actualBostKernelParam emb b o ho h0 pivot,map_zero]
  have chart := actualUUUChartIff (A:=curve) (W:=markedShort g₂ g₃) emb u rep
  refine ⟨D,B,k,c,unit,basic,hk,out,first,second,zero,law,?_,?_⟩
  · exact inverseUUVInstallCover emb b B L hl h hh (fieldSpecMap K ℂ ≫ o) ((Category.assoc _ _ _).trans origin)
      hs D unit basic (fun P hp => (chart P).mpr hp)
  intro J H F G p q t e l same
  let valid := fun z : uuvSharedPatch (curve:=curve) U₁ V₁ =>
    (∀ y : L.toScheme, y ∈ L.toScheme.basicOpen D → L.ι y ∈ z.1) ∧
    ∃ k' : z.1.toScheme ⟶ L.toScheme, z.2.1 = k' ≫ h ∧
      z.2.2.first = .inl (k' ≫ f) ∧ z.2.2.secondInput = .inl (k' ≫ g) ∧
      ∀ r : (CP₀).left ⟶ z.1.toScheme, (r ≫ k').appTop (h.appTop (actionPolarParam emb b)) = 0 →
        r.appTop z.2.2.value = 0
  have ok : valid ⟨G l,q l,e l⟩ := by
    rw [same]
    exact ⟨basic,k,rfl,first,second,zero⟩
  obtain ⟨bs,k',hq,ff,gg,zz⟩ := ok
  have neg : ∀ y : CP₀ ⟶ curve.variety, y.left (⊥ : PrimeSpectrum ℂ) ∈ U₁ →
      (y⁻¹).left (⊥ : PrimeSpectrum ℂ) ∈ U₁ := by
    intro y hy
    let P : curve.pointsOver ℂ := Additive.ofMul y
    exact (chart (-P)).mpr (neg_ne_zero.mpr ((chart P).mp hy))
  let n := actualAtlasNeg emb b u rep he d hd
  exact inverseUUVInstall emb b π i j hi hj F G p q t e l n.choose n.choose_spec.choose
    o origin hs dense neg L hl h hh D unit bs k' hq (k' ≫ f) (k' ≫ g) ff gg zz

#print axioms actualUUVPolarInverse
end
end Q484.HeightFull.ActualVectorAtlas
