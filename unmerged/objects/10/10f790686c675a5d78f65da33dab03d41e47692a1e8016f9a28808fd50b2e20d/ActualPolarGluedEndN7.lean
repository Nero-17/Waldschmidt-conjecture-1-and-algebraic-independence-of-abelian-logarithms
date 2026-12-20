import Q484.HeightFull.ActualPolarGluedUniversalN7
import Q484.HeightFull.ActualBostUniversalEndN7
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
open Q484.JointCrystal Q484.HeightFull.MarkedArchClassical
attribute [local instance] ActionJinModel.group ActionJinModel.comm
include rep in
theorem actualPolarGluedEndN7 [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)
    (basic : (V₀).toScheme.basicOpen (actionPolarParam emb b) = (V₀).ι ⁻¹ᵁ O₀)
    (hcover : (emb ⁻¹ᵁ U K 2) ⊔ (actionPolarOpen emb b) = ⊤) 
    (o : Spec (.of K) ⟶ (actionPolarOpen emb b).toScheme) (ho : o ≫ (actionPolarOpen emb b).ι = (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ curve.variety).left)
    {uniform : ℂ →+ curve.pointsOver ℂ}
    {S D P Y ζ : ℂ → ℂ} (disc : SlopeDisc S D P Y ζ ⊤)
    (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (onto : Function.Surjective uniform) (kernel : ∀ z, S z = 0 ↔ uniform z = 0)
    (aff : ∀ z, S z ≠ 0 → ∃ h, u (uniform z) = .some (P z) (Y z/2) h)
    (a : K) (image : Set.range emb = ↑(vectorCubicSet a b))
    [NumberField K] (ha : IsAffineOpen V₀)
    (W : WeierstrassCurve.Affine K)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    [DecidableEq ℂ] [((W.baseChange F).baseChange ℂ).toProjective.IsElliptic]
    (exp : ℂ →+ ((W.baseChange F).baseChange ℂ).toProjective.toAffine.Point)
    (z₁ z₂ t₁ t₂ : ℂ) (hli : LinearIndependent ℝ ![z₁,z₂])
    (diff : Differentiable ℂ S) (one : deriv S 0 = 1)
    (norm : deriv (deriv S) 0 = 0)
    (zeros : ∀ z, S z = 0 ↔ z ∈ (⟨z₁,z₂,hli⟩ : PeriodPair).lattice)
    (first : ∀ z, S (z+z₁) = -Complex.exp (t₁*(z+z₁/2)) * S z)
    (secondS : ∀ z, S (z+z₂) = -Complex.exp (t₂*(z+z₂/2)) * S z)
    (kerExp : ∀ z, exp z = 0 ↔ z ∈ (⟨z₁,z₂,hli⟩ : PeriodPair).lattice)
    (affExp : ∀ z ∉ (⟨z₁,z₂,hli⟩ : PeriodPair).lattice, ∃ h, exp z =
      .some ((⟨z₁,z₂,hli⟩ : PeriodPair).weierstrassP z)
        ((⟨z₁,z₂,hli⟩ : PeriodPair).derivWeierstrassP z/2) h)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosed L] [Algebra.IsAlgebraic K L]
    (src : VectorExtension (actualBostGeomBaseN7 curve L)) (hs : src.degree = 1)
    (q : ∀ F : VectorExtension curve, ActualBostGeometricArrowN7 src F)
    (unique : ∀ F (g : ActualBostGeometricArrowN7 src F), g = q F)
    (pushout : ∀ (E : VectorExtension curve) (hd : E.degree = 1) (F : VectorExtension curve) (a : Fin F.degree → L),
      (∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L))
        (v : Fin src.degree → Γ(T.left,⊤)) (w : Fin E.degree → Γ(T.left,⊤)),
        E.kernel T w = Additive.ofMul ((actualBostToTestsN7 (q E)).app s
          (src.kernel (actualBostTestN7 s) v).toMul) →
        F.kernel T (fun j => w ⟨0,by omega⟩ * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j))) =
          Additive.ofMul ((actualBostToTestsN7 (q F)).app s
            (src.kernel (actualBostTestN7 s) v).toMul)) →
      ∃ f : ActualBostPushedArrowN7 E F L,
        ∀ (T : Over (Spec (.of K))) (s : T ⟶ Over.mk (fieldSpecMap K L)) (z : Γ(T.left,⊤)),
          actualBostTestLiftN7 (E:=E) s (E.kernel T (fun _ => z)).toMul ≫ f.val =
            actualBostTestLiftN7 (E:=F) s (F.kernel T (fun j =>
              z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j)))).toMul) 
    (c₂ c₃ : K) [(markedShort c₂ c₃).IsElliptic]
    (jin : ActionJinModel (markedShort c₂ c₃).a₄ (markedShort c₂ c₃).a₆)
    (formula : (∀ archEmb : K →+* ℂ, letI := archEmb.toAlgebra; letI := vectorArchShortElliptic c₂ c₃ archEmb
    ∀ x y : Over.mk (fieldSpecMap K ℂ) ⟶ jin.X,
      ∀ P Q R : ellipticTriple (((markedShort c₂ c₃).baseChange K).baseChange ℂ).toProjective,
        Normalized (L := ℂ) (K := K) (I := Fin 3) (x.left ≫ jin.i) P.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) (y.left ≫ jin.i) Q.val →
        Normalized (L := ℂ) (K := K) (I := Fin 3) ((x*y).left ≫ jin.i) R.val →
        vectorCubicCases ((((markedShort c₂ c₃).baseChange K).baseChange ℂ).toProjective).a₄ P.val Q.val R.val))
    (i : jin.X ≅ curve.variety) (ih : IsMonHom i.hom) (ii : IsMonHom i.inv) :
    ActionJinClassification jin ∧ ActionArchLaw c₂ c₃ jin := by
  obtain ⟨E,hd,hu⟩ := actualPolarGluedUniversalN7 (F:=F) emb b u rep hb he basic hcover o ho
    disc simple onto kernel aff a image ha W ha₁ ha₂ ha₃ ha₄ ha₆ exp z₁ z₂ t₁ t₂ hli
    diff one norm zeros first secondS kerExp affExp L src hs q unique pushout
  exact actualBostUniversalLawN7 c₂ c₃ jin formula i ih ii E hu hd
#print axioms actualPolarGluedEndN7
end
end Q484.HeightFull.ActualVectorAtlas
