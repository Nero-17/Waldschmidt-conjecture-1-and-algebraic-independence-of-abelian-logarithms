import Q484.HeightFull.ActualBostKernelPolarCharts
import Q484.HeightFull.ActualVectorAtlasGroupPolarData
import Q484.HeightFull.ActualVectorAtlasGroupPolarCharts
import Q484.HeightFull.ActualBostKernelInstalled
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
set_option maxHeartbeats 6800000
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
include rep in
theorem actualBostKernelPolarData [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (d : Γ((I₀).toScheme,⊤))
    (hd : d * (curve.variety.left.homOfLE (show I₀ ≤ actionPolarOpen emb b from inf_le_right)).appTop (actionPolarParam emb b) = 1)
    (i : 𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ⟶ X) (j : 𝔸(Unit; (actionPolarOpen emb b).toScheme) ⟶ X)
    (hi : IsPullback (𝔸(Unit; (emb ⁻¹ᵁ U K 2).toScheme) ↘ (emb ⁻¹ᵁ U K 2).toScheme) i (emb ⁻¹ᵁ U K 2).ι π)
    (hj : IsPullback (𝔸(Unit; (actionPolarOpen emb b).toScheme) ↘ (actionPolarOpen emb b).toScheme) j (actionPolarOpen emb b).ι π)
    (glue : picGeoGlueFirst (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) ≫ i = second (emb ⁻¹ᵁ U K 2) (actionPolarOpen emb b) d ≫ j)
    {P Q : Type} (B : P → (pullback σ σ).Opens) (C : Q → (pullback σ σ).Opens)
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
    (hcover : (emb ⁻¹ᵁ U K 2) ⊔ (actionPolarOpen emb b) = ⊤) 
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) (ho : o ≫ (actionPolarOpen emb b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    (pair : PolarComm emb b u rep π he d hd i j B C p q c e o ∧ PolarAssocTest emb b u rep π he d hd i j B C p q c e o)
    (unit : PolarUnit emb b u rep π he d hd i j B C p q c e o)
    (inverse : PolarInverse emb b u rep π he d hd i j B C p q c e o) :
    let Y := Over.mk (π ≫ σ)
    ∀ (f g : (C vvv).toScheme ⟶ (actionPolarOpen emb b).toScheme),
    (e vvv).first = .inr f → (e vvv).secondInput = .inr g →
    f ≫ (actionPolarOpen emb b).ι = (C vvv).ι ≫ pullback.fst σ σ →
    ∀ (origin : Spec (.of K) ⟶ (C vvv).toScheme),
    origin ≫ (C vvv).ι = (CartesianMonoidalCategory.lift
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety)
      (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety)).left →
    (∀ t : Spec (.of K) ⟶ (C vvv).toScheme, t ≫ f = o → t.appTop (e vvv).value = 0) →
    ∃ E : VectorExtension curve, E.total = Y ∧ E.degree = 1 ∧ HEq E.projection.left π := by
  exact actualBostKernelPolarCharts emb b u rep π hb he d hd i j hi hj glue B C sec tan uvu vuu uuv vvv
    indicesU indicesV h₁ h₂ h₃ h₄ h₅ p q hp hq c e law_sec law_tan law_uvu law_vuu law_uuv law_vvv
    hcover o ho pair.1 pair.2 unit inverse
#print axioms actualBostKernelPolarData
end
end Q484.HeightFull.ActualVectorAtlas
