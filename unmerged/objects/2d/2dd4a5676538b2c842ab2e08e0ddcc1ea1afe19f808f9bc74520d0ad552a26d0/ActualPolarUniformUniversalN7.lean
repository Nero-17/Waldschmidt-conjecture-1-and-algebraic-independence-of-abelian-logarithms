import Q484.HeightFull.ActualPolarSigmaUniversalN7
import Q484.HeightFull.ActualPolarUniformInputN7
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
theorem actualPolarUniformUniversalN7 [IrreducibleSpace curve.variety.left] (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b) (he : emb ≫ projection (Fin 3) K = curve.variety.hom)

    {S : ℂ → ℂ}
    (a : K) (image : Set.range emb = ↑(vectorCubicSet a b))
    [CharZero K]
    (W : WeierstrassCurve.Affine K)
    (ha₁ : W.a₁ = 0) (ha₂ : W.a₂ = 0) (ha₃ : W.a₃ = 0)
    (ha₄ : W.a₄ = a) (ha₆ : W.a₆ = b)
    {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ]
    [((W.baseChange F).baseChange ℂ).toProjective.IsElliptic]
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
    (surj : Function.Surjective exp) (hfour : (markedShort g₂ g₃).a₄ = algebraMap K ℂ a)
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
              z * s.left.appTop ((Scheme.ΓSpecIso (.of L)).inv (a j)))).toMul) :
    ∃ E : VectorExtension curve, E.degree = 1 ∧ E.universal := by
  have eqC : (W.baseChange F).baseChange ℂ = markedShort g₂ g₃ := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map,
      ha₁, ha₂, ha₃, ha₄, ha₆, IsScalarTower.algebraMap_apply K F ℂ,
      show (markedShort g₂ g₃).a₁ = 0 from rfl,
      show (markedShort g₂ g₃).a₂ = 0 from rfl,
      show (markedShort g₂ g₃).a₃ = 0 from rfl, hfour, hb]
  let p : PeriodPair := ⟨z₁,z₂,hli⟩
  have transport : ∀ (C : WeierstrassCurve.Affine ℂ) [C.IsElliptic],
      C = markedShort g₂ g₃ →
      (∃ e : ℂ →+ C.Point, Function.Surjective e ∧
        (∀ z, e z = 0 ↔ z ∈ p.lattice) ∧
        ∀ z ∉ p.lattice, ∃ h, e z = .some (p.weierstrassP z) (p.derivWeierstrassP z / 2) h) →
      ∃ e : ℂ →+ (markedShort g₂ g₃).Point, Function.Surjective e ∧
        (∀ z, e z = 0 ↔ z ∈ p.lattice) ∧
        ∀ z ∉ p.lattice, ∃ h, e z = .some (p.weierstrassP z) (p.derivWeierstrassP z / 2) h := by
    intro C inst h
    subst C
    exact fun h => h
  obtain ⟨e, se, ke, ae⟩ := transport _ eqC ⟨exp, surj, kerExp, affExp⟩
  obtain ⟨uniform, onto, kernel, aff⟩ :=
    actualPolarUniformInputN7 (Λ := ↑p.lattice) (P := p.weierstrassP)
      (Y := p.derivWeierstrassP) u e se zeros ke ae
  exact actualPolarSigmaUniversalN7 (F:=F) emb b u rep hb he a image W ha₁ ha₂ ha₃ ha₄ ha₆
    exp z₁ z₂ t₁ t₂ hli diff one norm zeros first secondS kerExp affExp onto
    (fun z => (kernel z).symm.trans (zeros z))
    (fun z hz => aff z (fun h => hz ((zeros z).mp h))) L src hs q unique pushout
#print axioms actualPolarUniformUniversalN7
end
end Q484.HeightFull.ActualVectorAtlas
