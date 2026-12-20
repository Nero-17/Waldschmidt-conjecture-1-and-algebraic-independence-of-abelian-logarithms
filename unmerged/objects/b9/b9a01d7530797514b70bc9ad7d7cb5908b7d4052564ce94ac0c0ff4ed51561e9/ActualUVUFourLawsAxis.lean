import Q484.HeightFull.ActualUVUUnitPolarAxis
import Q484.HeightFull.ActualBostKernelPolarData
import Q484.HeightFull.ActualUVUUnitPolar
import Q484.HeightFull.ActualUVUInversePolar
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
set_option maxRecDepth 5000
local notation "O₀" => (emb ⁻¹ᵁ U K 2)
local notation "V₀" => (actionPolarOpen emb b)
local notation "L₀" => (((pullback.fst σ σ) ⁻¹ᵁ (O₀) ⊓ (pullback.snd σ σ) ⁻¹ᵁ (O₀) ⊓ μ₀ ⁻¹ᵁ (O₀)) : (pullback σ σ).Opens)

local notation "U₁" => (emb ⁻¹ᵁ U K 2)
local notation "V₁" => (actionPolarOpen emb b)
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ


local notation "X₀" => (Over.mk (π ≫ σ))
set_option backward.isDefEq.respectTransparency false
include rep in
theorem actualUVUFourLawsAxis [Smooth π] [Smooth (π ≫ σ)] [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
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
    (L : (pullback σ σ).Opens)
    (hl : (F₁ ⁻¹ᵁ U₁) ⊓ (F₂ ⁻¹ᵁ U₁) ⊓ (μ₀ ⁻¹ᵁ V₁) ≤ L)
    (f g : L.toScheme ⟶ (U₁).toScheme) (h : L.toScheme ⟶ (V₁).toScheme)
    (hf : f ≫ (U₁).ι = L.ι ≫ F₁) (hg : g ≫ (U₁).ι = L.ι ≫ F₂)
    (hh : h ≫ (V₁).ι = L.ι ≫ μ₀)
    (M : (pullback σ σ).Opens)
    (v : M.toScheme ⟶ (V₀).toScheme) (w outM : M.toScheme ⟶ (O₀).toScheme)
    (hv : v ≫ (V₀).ι = M.ι ≫ F₁) (hw : w ≫ (O₀).ι = M.ι ≫ F₂)
    (houtM : outM ≫ (O₀).ι = M.ι ≫ μ₀) :
    let pr : X₀ ⟶ curve.variety := Over.homMk π rfl
    let zero := actualBostKernelPoint pr V₀ j hj o ho (𝟙_ (Over (Spec (.of K)))) 0
    let axis := (lift (toUnit X₀ ≫ zero) (𝟙 X₀)).left ≫ pairBase π σ
    Dense ((axis ⁻¹ᵁ M : X.Opens) : Set X) →
    ∃ (fₛ gₛ rₛ : (L₀).toScheme ⟶ (O₀).toScheme),
      fₛ ≫ (O₀).ι = (L₀).ι ≫ pullback.fst σ σ ∧
      gₛ ≫ (O₀).ι = (L₀).ι ≫ pullback.snd σ σ ∧
      rₛ ≫ (O₀).ι = (L₀).ι ≫ μ₀ ∧
    ∃ (Bₛ : (pullback σ σ).Opens) (pₛ : Bₛ.toScheme ⟶ (L₀).toScheme)
      (cₛ : BaseCorrection O₀ V₀ σ Bₛ),
      pₛ ≫ (L₀).ι = Bₛ.ι ∧ cₛ.first = .inl (pₛ ≫ fₛ) ∧ cₛ.secondInput = .inl (pₛ ≫ gₛ) ∧
      cₛ.value * ((pₛ ≫ gₛ).appTop (actualAffinePivotRatio emb 0)-(pₛ ≫ fₛ).appTop (actualAffinePivotRatio emb 0)) =
        (pₛ ≫ fₛ).appTop (actualAffinePivotRatio emb 1)-(pₛ ≫ gₛ).appTop (actualAffinePivotRatio emb 1) ∧
      ((pₛ ≫ rₛ) ≫ (O₀).ι = Bₛ.ι ≫ μ₀) ∧
      (∀ z v : ℂ, S z ≠ 0 → S v ≠ 0 → S (z+v) ≠ 0 → P z ≠ P v →
        ∃ w : Spec (.of ℂ) ⟶ Bₛ.toScheme,
          w ≫ Bₛ.ι = (lift (uniform z).toMul (uniform v).toMul).left) ∧
    ∃ (Bᵤ : (pullback σ σ).Opens) (pᵤ : Bᵤ.toScheme ⟶ M.toScheme)
      (cᵤ : BaseCorrection O₀ V₀ σ Bᵤ),
      pᵤ ≫ M.ι = Bᵤ.ι ∧ (∀ z : Spec (.of ℂ) ⟶ M.toScheme, z.appTop (v.appTop (actionPolarParam emb b)) = 0 → ∃ t : Spec (.of ℂ) ⟶ Bᵤ.toScheme, t ≫ Bᵤ.ι = z ≫ M.ι) ∧ Dense ((axis ⁻¹ᵁ Bᵤ : X.Opens) : Set X) ∧
      (pᵤ ≫ outM) ≫ (O₀).ι = Bᵤ.ι ≫ μ₀ ∧
      OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A:=curve) I₀ F₁ F₂)
        (actualUUUSlope (A:=curve) I₀ F₁ F₂ u) cᵤ (.inl (pᵤ ≫ outM)) ∧
    ∃ (Dᵢ : Γ(L.toScheme,⊤)) (Bᵢ : (pullback σ σ).Opens)
      (kᵢ : Bᵢ.toScheme ⟶ L.toScheme) (cᵢ : BaseCorrection U₁ V₁ σ Bᵢ),
      (∀ φ : Γ(L.toScheme,⊤) →+* ℂ, φ (h.appTop (actionPolarParam emb b)) = 0 → φ Dᵢ = 1) ∧
      (∀ t : L.toScheme, t ∈ L.toScheme.basicOpen Dᵢ → L.ι t ∈ Bᵢ) ∧
      kᵢ ≫ L.ι = Bᵢ.ι ∧ (kᵢ ≫ h) ≫ (V₁).ι = Bᵢ.ι ≫ μ₀ ∧
      cᵢ.first = .inl (kᵢ ≫ f) ∧ cᵢ.secondInput = .inl (kᵢ ≫ g) ∧
      (∀ r : (CP₀).left ⟶ Bᵢ.toScheme, (r ≫ kᵢ).appTop (h.appTop (actionPolarParam emb b)) = 0 →
        r.appTop cᵢ.value = 0) ∧
      OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A:=curve) I₀ F₁ F₂)
        (actualUUUSlope (A:=curve) I₀ F₁ F₂ u) cᵢ (.inr (kᵢ ≫ h)) ∧
      (∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q = 0 → polarPairIn (A:=curve) Bᵢ P Q) ∧
    ∀ {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
    (sec tan uvu vuu : P) (uuv vvv : Q)
    (indicesU : ∀ k : P, k = sec ∨ k = tan ∨ k = uvu ∨ k = vuu)
    (indicesV : ∀ k : Q, k = uuv ∨ k = vvv)
    (h₁ : ∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
       (CartesianMonoidalCategory.lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ B sec ⊔ B tan)
    (h₂ : ∀ P : curve.pointsOver ℂ, P ≠ 0 → polarPairIn (A := curve) (B uvu) P 0)
    (h₃ : ∀ Q : curve.pointsOver ℂ, Q ≠ 0 → polarPairIn (A := curve) (B vuu) 0 Q)
    (h₄ : ∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q = 0 →
      polarPairIn (A := curve) (C uuv) P Q)
    (h₅ : polarPairIn (A := curve) (C vvv) 0 0)
    (p : ∀ k, (B k).toScheme ⟶ (emb ⁻¹ᵁ U K 2).toScheme) (q : ∀ l, (C l).toScheme ⟶ (actionPolarOpen emb b).toScheme)
    (hp : ∀ k, p k ≫ (emb ⁻¹ᵁ U K 2).ι = (B k).ι ≫ μ₀)
    (hq : ∀ l, q l ≫ (actionPolarOpen emb b).ι = (C l).ι ≫ μ₀)
    (c : ∀ k, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (B k)) (e : ∀ l, BaseCorrection (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) σ (C l))
    (law_sec : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c sec) (.inl (p sec)))
    (law_tan : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c tan) (.inl (p tan)))
    (law_uvu : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c uvu) (.inl (p uvu)))
    (law_vuu : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (c vuu) (.inl (p vuu)))
    (law_uuv : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (e uuv) (.inr (q uuv)))
    (law_vvv : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (e vvv) (.inr (q vvv)))
    (hs : (⟨B sec,p sec,c sec⟩ : uuuPatch (curve:=curve) O₀ V₀) = ⟨Bₛ,pₛ ≫ rₛ,cₛ⟩)
    (hu : (⟨B vuu,p vuu,c vuu⟩ : uuuPatch (curve:=curve) O₀ V₀) = ⟨Bᵤ,pᵤ ≫ outM,cᵤ⟩)
    (hi' : (⟨C uuv,q uuv,e uuv⟩ : uuvSharedPatch (curve:=curve) O₀ V₀) = ⟨Bᵢ,kᵢ ≫ h,cᵢ⟩),
    let Y := Over.mk (π ≫ σ)
    ∀ (f g : (C vvv).toScheme ⟶ (actionPolarOpen emb b).toScheme),
    (e vvv).first = .inr f → (e vvv).secondInput = .inr g →
    f ≫ (actionPolarOpen emb b).ι = (C vvv).ι ≫ pullback.fst σ σ →
    (∀ t : Spec (.of K) ⟶ (C vvv).toScheme, t ≫ f = o → t.appTop (e vvv).value = 0) →
    ∃ E : VectorExtension curve, E.total = Y ∧ E.degree = 1 ∧ HEq E.projection.left π := by
  intro pr zero axis denseM
  letI : LocallyOfFiniteType (X₀).hom :=
    inferInstanceAs (LocallyOfFiniteType (π ≫ σ))
  obtain ⟨fs,gs,rs,hfs,hgs,hrs,Bs,ps,cs,hps,h₁s,h₂s,chord,out,reach,tests⟩ :=
    actualUUUPolarTests emb b u rep π he d hd i j hi disc simple onto kernel dense aff
  obtain ⟨Bu,pu,cu,hpu,axisMem,du,ou,lu,unitLaw⟩ :=
    unitVUUPolarAxis π emb b d hd h0 pivot u rep hb i j hi hj o ho a he image v w hv hw outM houtM denseM
  obtain ⟨Di,Bi,ki,ci,hDi,coveri,hki,oi,fi,gi,zi,li,ri,inverseLaw⟩ :=
    actualUUVPolarInverse emb b u rep π hb a he image d hd i j hi hj o ho h0 pivot dense L hl f g h hf hg hh
  refine ⟨fs,gs,rs,hfs,hgs,hrs,Bs,ps,cs,hps,h₁s,h₂s,chord,out,reach,
    Bu,pu,cu,hpu,axisMem,du,ou,lu,Di,Bi,ki,ci,hDi,coveri,hki,oi,fi,gi,zi,li,ri,?_⟩
  intro J H B C sec tan uvu vuu uuv vvv indicesU indicesV h₁ h₂ h₃ h₄ h₅ p q hp hq c e ls lt lr lu' li' lv hs hu hi'
  exact actualBostKernelPolarData emb b u rep π hb he d hd i j hi hj glue B C sec tan uvu vuu uuv vvv
    indicesU indicesV h₁ h₂ h₃ h₄ h₅ p q hp hq c e ls lt lr lu' li' lv hcover o ho
    (tests B C p q c e o sec hs) (unitLaw B C p q c e vuu hu) (inverseLaw B C p q c e uuv hi')
#print axioms actualUVUFourLawsAxis
end
end Q484.HeightFull.ActualVectorAtlas


