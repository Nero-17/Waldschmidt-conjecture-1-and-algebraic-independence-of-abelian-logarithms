import Q484.HeightFull.VectorCubicPair
import Q484.HeightFull.VectorCubicLawDescent
open Q484.JointCrystal Q484.Height
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K F : Type} [Field K] [Field F] [DecidableEq F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ]  {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorCubicPresentation [(C₀).IsElliptic] [(W.baseChange F).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

    (law : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine C₀ R = tripleToAffine C₀ P + tripleToAffine C₀ Q) 

    (exp : ℂ →+ (C₀).toAffine.Point) (Λ : ℤ × ℤ →+ ℂ)
    (surj : Function.Surjective exp) (inj : Function.Injective Λ)
    (kernel : ∀ z, exp z = 0 ↔ ∃ v, Λ v = z) :
    ∃ (b : A.pointsOver F ≃+ (W.baseChange F).Point) (c : A.pointsOver ℂ ≃+ (C₀).toAffine.Point),
    let r : CurvePresentation W F := ⟨A,b,c,exp,Λ,surj,inj,kernel⟩
    VectorCubicRep e r.b ∧ VectorCubicRep e r.c ∧
    (∀ v : A.pointsOver F, complexPointEmbedding W F (r.b v) =
      r.c (restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) v)) ∧
    ∀ y : A.pointsOver ℂ, ∃ Q : ellipticTriple C₀, tripleToAffine C₀ Q = r.c y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, Q.val j = Q.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j := by
  letI := NormedField.induced F ℂ (algebraMap F ℂ) (algebraMap F ℂ).injective
  have lawF := vectorCubicLawDescent (F:=F) e W he image h₁ h₂ h₃ law
  obtain ⟨b,c,hb,hc,rep⟩ := vectorCubicPair (F:=F) e W he image h₁ h₂ h₃ law lawF
  let r : CurvePresentation W F := ⟨A,b,c,exp,Λ,surj,inj,kernel⟩
  exact ⟨b,c,hb,hc,vectorCubicChangeField r e hb hc,rep⟩
#print axioms vectorCubicPresentation
end Q484.HeightFull
