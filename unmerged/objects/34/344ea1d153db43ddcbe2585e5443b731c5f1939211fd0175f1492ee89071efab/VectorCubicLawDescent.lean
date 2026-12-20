import Q484.HeightFull.VectorCubicValue
import Q484.HeightFull.VectorPlaneTripleInj
import Q484.HeightFull.VectorCubicChange
import Q484.Height.ComplexEmbedding
open Q484.Height
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K F : Type} [Field K] [NormedField F] [DecidableEq F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ]  {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorCubicLawDescent [(C₀).IsElliptic] [(W.baseChange F).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

    (law : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine C₀ R = tripleToAffine C₀ P + tripleToAffine C₀ Q) :
    ∀ x y : A.pointsOver F, ∀ P Q R : ellipticTriple (W.baseChange F).toProjective,
      Normalized (L := F) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := F) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine (W.baseChange F).toProjective R = tripleToAffine (W.baseChange F).toProjective P + tripleToAffine (W.baseChange F).toProjective Q := by
  have ha : (C₀).a₁ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁]
  have hb : (C₀).a₂ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₂]
  have hc : (C₀).a₃ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₃]
  have hd : (C₀).a₄ = algebraMap K ℂ W.a₄ := (IsScalarTower.algebraMap_apply K F ℂ _).symm
  have hf : (C₀).a₆ = algebraMap K ℂ W.a₆ := (IsScalarTower.algebraMap_apply K F ℂ _).symm
  obtain ⟨P,hp⟩ := vectorPlaneTriple e C₀
    (vectorCubicEquation e he W.a₄ W.a₆ image C₀ ha hb hc hd hf)
  let f := restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ))
  intro x y B D R hx hy hr
  have change (v : A.pointsOver F) (T : ellipticTriple (W.baseChange F))
      (ht : Normalized (L := F) (K := K) (I := Fin 3) (v.toMul.left ≫ e) T.val) :
      complexPointEmbedding W F (tripleToAffine (W.baseChange F) T) = tripleToAffine C₀ (P (f v)) :=
    vectorCubicChange e (W.baseChange F) v T (P (f v)) ht (hp (f v))
  apply complexPointEmbedding_injective W F
  rw [map_add,change x B hx,change y D hy,change (x+y) R hr,map_add f]
  exact law _ _ _ _ _ (hp _) (hp _) (hp _)
#print axioms vectorCubicLawDescent
end Q484.HeightFull
