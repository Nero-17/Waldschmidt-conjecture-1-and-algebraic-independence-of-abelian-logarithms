import Q484.HeightFull.ActualPolarLawVVVSample
import Q484.HeightFull.ActualVectorAtlasGroupShared
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

open ActualVectorAtlas
open CategoryTheory.Limits CartesianMonoidalCategory
set_option quotPrecheck false
local notation "σ" => C.variety.hom
local notation "F₁" => pullback.fst σ σ
local notation "F₂" => pullback.snd σ σ
local notation "μ₀" => (fst C.variety C.variety * snd C.variety C.variety).left
include rep in
theorem actualVVVOnPatch [IrreducibleSpace C.variety.left]
    (hb : (markedShort g₂ g₃).a₆ = algebraMap K ℂ b)
    {B : (pullback σ σ).Opens}
    (patch : BaseCorrection (e ⁻¹ᵁ U K 2) (actionPolarOpen e b) σ B)
    (p q r : B.toScheme ⟶ (actionPolarOpen e b).toScheme)
    (hf : patch.first = .inr p) (hg : patch.secondInput = .inr q)
    (hr : r ≫ (actionPolarOpen e b).ι = B.ι ≫ μ₀)
    (l c : Γ(B.toScheme,⊤)) :
    let s := actionPolarParam e b
    let W := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    let O := (e ⁻¹ᵁ U K 2) ⊓ actionPolarOpen e b
    p.appTop W = l*p.appTop s + c →
    q.appTop W = l*q.appTop s + c →
    (∀ (φ : Γ(B.toScheme,⊤) →+* ℂ) (m i j k : ℂ),
      φ c*m = φ l → φ (p.appTop s)*i = 1 →
      φ (q.appTop s)*j = 1 → φ (r.appTop s)*k = 1 →
      φ patch.value = -m+k-i-j) →
    OnPatch s μ₀ (actualUUUTest (A:=C) O F₁ F₂)
      (actualUUUSlope (A:=C) O F₁ F₂ u) patch (.inr r) := by
  intro s W O hl hl' law
  exact polarLawVVVShared patch p q r hf hg μ₀ hr s W l c hl hl' law
    (actualUUUTest (A:=C) O F₁ F₂) (actualUUUSlope (A:=C) O F₁ F₂ u)
    (actualVVVSample e b u rep hb)

#print axioms actualVVVOnPatch
end Q484.HeightFull
