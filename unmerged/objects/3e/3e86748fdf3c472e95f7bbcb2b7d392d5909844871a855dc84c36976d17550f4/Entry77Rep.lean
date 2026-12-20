import Q484.Katz.Entry77RepAction
import Q484.Katz.Entry77SelectAxis
import Q484.SingleCrystal.WindowBettiPeriod
namespace Q484.Katz
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Readout Q484.JointCrystal
open Q484.Projection.ProjectiveChart Q484.Height Q484.HeightFull WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Topology Classical
attribute [local instance] sectionAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]

open Q484.AddChange Q484.Local

open Q484.AddGraph Q484.Main Q484.Curve
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
theorem entry77Rep [NumberField K] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K) [(W.baseChange L).IsElliptic]
    [((W.baseChange L).baseChange ℂ).IsElliptic] [((W.baseChange K).baseChange ℂ).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (r : VectorArchInput (A:=A) e W)
    (exp : ℂ →+ ((W.baseChange L).baseChange ℂ).Point) (Λ : ℤ × ℤ →+ ℂ)
    (surj : Function.Surjective exp) (inj : Function.Injective Λ)
    (kernel : ∀ z, exp z = 0 ↔ ∃ v, Λ v = z) :
    ∃ (b : A.pointsOver L ≃+ (W.baseChange L).Point)
      (c : A.pointsOver ℂ ≃+ ((W.baseChange L).baseChange ℂ).Point),
      VectorCubicRep e b ∧ VectorCubicRep e c ∧
      (∀ v : A.pointsOver L, complexPointEmbedding W L (b v) =
        c (restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K L ℂ)) v)) ∧
      (letI := weierstrassAction W L
       ∀ (g : L ≃ₐ[K] L) y, b (g • y) = g • b y) ∧
      ∀ z x y h, b z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1] := by
  let law := fun (C : WeierstrassCurve.Affine ℂ) [C.IsElliptic] =>
    ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine C R = tripleToAffine C P + tripleToAffine C Q
  have transfer (C B : WeierstrassCurve.Affine ℂ) [C.IsElliptic] [B.IsElliptic]
      (eq : C = B) : law B → law C := by
    subst B
    exact id
  have hLaw : law ((W.baseChange L).baseChange ℂ) := by
    apply transfer _ _ (bettiComplexEq W K L)
    exact vectorCubicLaw e ((W.baseChange K).baseChange ℂ).toProjective
      (by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁])
      (by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₂])
      (by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₃]) r.coord
  obtain ⟨b,c,rep,rep',embed,_⟩ := vectorCubicPresentation (A:=A) (F:=L) e W he image h₁ h₂ h₃
    hLaw exp Λ surj inj kernel
  exact ⟨b,c,rep,rep',embed,entry77RepAction e W b rep⟩
#print axioms entry77Rep
end Q484.Katz
