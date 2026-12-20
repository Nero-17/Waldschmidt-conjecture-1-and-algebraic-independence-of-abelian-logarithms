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
theorem actualUVUSixCharts [Smooth π] [Smooth (π ≫ σ)] [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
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
      pᵤ ≫ M.ι = Bᵤ.ι ∧ Dense ((axis ⁻¹ᵁ Bᵤ : X.Opens) : Set X) ∧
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
    ∀ (Bt Br Cv : (pullback σ σ).Opens)
      (pt : Bt.toScheme ⟶ (O₀).toScheme) (pr' : Br.toScheme ⟶ (O₀).toScheme)
      (qv : Cv.toScheme ⟶ (V₀).toScheme)
      (ct : BaseCorrection O₀ V₀ σ Bt) (cr : BaseCorrection O₀ V₀ σ Br)
      (ev : BaseCorrection O₀ V₀ σ Cv)
      (ht : pt ≫ (O₀).ι = Bt.ι ≫ μ₀) (hr : pr' ≫ (O₀).ι = Br.ι ≫ μ₀)
      (hv' : qv ≫ (V₀).ι = Cv.ι ≫ μ₀)
    (h₁ : ∀ P Q : curve.pointsOver ℂ, P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 →
       (CartesianMonoidalCategory.lift P.toMul Q.toMul).left (⊥ : PrimeSpectrum ℂ) ∈ Bₛ ⊔ Bt)
    (h₂ : ∀ P : curve.pointsOver ℂ, P ≠ 0 → polarPairIn (A := curve) (Br) P 0)
    (h₃ : ∀ Q : curve.pointsOver ℂ, Q ≠ 0 → polarPairIn (A := curve) (Bᵤ) 0 Q)
    (h₅ : polarPairIn (A := curve) (Cv) 0 0)
    (law_sec : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (cₛ) (.inl (pₛ ≫ rₛ)))
    (law_tan : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (ct) (.inl (pt)))
    (law_uvu : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (cr) (.inl (pr')))
    (law_vvv : OnPatch (actionPolarParam emb b) μ₀ (actualUUUTest (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ)) (actualUUUSlope (A := curve) I₀ (pullback.fst σ σ) (pullback.snd σ σ) u) (ev) (.inr (qv))),
    let Y := Over.mk (π ≫ σ)
    ∀ (f g : (Cv).toScheme ⟶ (actionPolarOpen emb b).toScheme),
    (ev).first = .inr f → (ev).secondInput = .inr g →
    f ≫ (actionPolarOpen emb b).ι = (Cv).ι ≫ pullback.fst σ σ →
    ∀ (origin : Spec (.of K) ⟶ (Cv).toScheme),
    origin ≫ (Cv).ι = (CartesianMonoidalCategory.lift
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety)
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety)).left →
    (∀ t : Spec (.of K) ⟶ (Cv).toScheme, t ≫ f = o → t.appTop (ev).value = 0) →
    ∃ E : VectorExtension curve, E.total = Y ∧ E.degree = 1 ∧ HEq E.projection.left π := by
  intro pr zero axis denseM
  obtain ⟨fs,gs,rs,hfs,hgs,hrs,Bs,ps,cs,hps,h₁s,h₂s,chord,out,reach,
    Bu,pu,cu,hpu,du,ou,lu,Di,Bi,ki,ci,hDi,coveri,hki,oi,fi,gi,zi,li,ri,install⟩ :=
    actualUVUFourLaws emb b u rep π hb he d hd i j hi hj glue hcover o ho disc simple onto kernel aff
      a image h0 pivot dense L hl f g h hf hg hh M v w outM hv hw houtM denseM
  refine ⟨fs,gs,rs,hfs,hgs,hrs,Bs,ps,cs,hps,h₁s,h₂s,chord,out,reach,
    Bu,pu,cu,hpu,du,ou,lu,Di,Bi,ki,ci,hDi,coveri,hki,oi,fi,gi,zi,li,ri,?_⟩
  intro Bt Br Cv pt pr' qv ct cr ev ht hr hv' h₁ h₂ h₃ h₅ ls lt lr lv
  let left : Bool × Bool → uuuPatch (curve:=curve) O₀ V₀
    | (false,false) => ⟨Bs,ps ≫ rs,cs⟩
    | (false,true) => ⟨Bt,pt,ct⟩
    | (true,false) => ⟨Br,pr',cr⟩
    | (true,true) => ⟨Bu,pu ≫ outM,cu⟩
  let right : Bool → uuvSharedPatch (curve:=curve) O₀ V₀
    | false => ⟨Bi,ki ≫ h,ci⟩
    | true => ⟨Cv,qv,ev⟩
  have hp : ∀ k, (left k).2.1 ≫ (O₀).ι = (left k).1.ι ≫ μ₀ := by
    rintro ⟨x,y⟩
    cases x <;> cases y
    · exact out
    · exact ht
    · exact hr
    · exact ou
  have hq : ∀ k, (right k).2.1 ≫ (V₀).ι = (right k).1.ι ≫ μ₀ := by
    intro x
    cases x
    · exact oi
    · exact hv'
  exact install (fun k => (left k).1) (fun k => (right k).1)
    (false,false) (false,true) (true,false) (true,true) false true
    (by rintro ⟨x,y⟩; cases x <;> cases y <;> simp) (by intro x; cases x <;> simp)
    h₁ h₂ h₃ ri h₅ (fun k => (left k).2.1) (fun k => (right k).2.1) hp hq
    (fun k => (left k).2.2) (fun k => (right k).2.2) ls lt lr lu li lv rfl rfl rfl
#print axioms actualUVUSixCharts
end
end Q484.HeightFull.ActualVectorAtlas
