import Q484.HeightFull.VectorCubicChangeField
import Q484.HeightFull.VectorCubicFieldEquiv
import Q484.HeightFull.VectorCubicValue
import Q484.HeightFull.VectorPlaneTripleInj
import Q484.HeightFull.VectorCubicInfinity
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K F : Type} [Field K] [NormedField F] [DecidableEq F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ] [DecidableEq ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorCubicPair [(C₀).IsElliptic] [(W.baseChange F).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

    (law : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine C₀ R = tripleToAffine C₀ P + tripleToAffine C₀ Q) 
    (lawF : ∀ x y : A.pointsOver F, ∀ P Q R : ellipticTriple (W.baseChange F).toProjective,
      Normalized (L := F) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := F) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine (W.baseChange F).toProjective R = tripleToAffine (W.baseChange F).toProjective P + tripleToAffine (W.baseChange F).toProjective Q) :

    ∃ (b : A.pointsOver F ≃+ (W.baseChange F).Point) (c : A.pointsOver ℂ ≃+ (C₀).toAffine.Point),
      VectorCubicRep e b ∧ VectorCubicRep e c ∧
      ∀ y : A.pointsOver ℂ, ∃ Q : ellipticTriple C₀, tripleToAffine C₀ Q = c y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, Q.val j = Q.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j := by
  obtain ⟨b,rep⟩ := vectorCubicFieldEquiv (F:=F) e W he image h₁ h₂ h₃ lawF
  choose R hr hrb using rep
  have ha : (C₀).a₁ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁]
  have hb : (C₀).a₂ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₂]
  have hc : (C₀).a₃ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₃]
  have hd : (C₀).a₄ = algebraMap K ℂ W.a₄ := (IsScalarTower.algebraMap_apply K F ℂ _).symm
  have hf : (C₀).a₆ = algebraMap K ℂ W.a₆ := (IsScalarTower.algebraMap_apply K F ℂ _).symm
  obtain ⟨P,hp⟩ := vectorPlaneTriple e C₀
    (vectorCubicEquation e he W.a₄ W.a₆ image C₀ ha hb hc hd hf)
  have hi := vectorPlaneTripleInj e he C₀ P hp
  have hs := vectorCubicTripleOnto (F:=F) e W he image h₁ h₂ h₃ P hp
  let u : A.pointsOver ℂ ≃+ (C₀).toAffine.Point :=
    { Equiv.ofBijective (fun y => tripleToAffine C₀ (P y)) ⟨hi,hs⟩ with
      map_add' := fun x y => law x y _ _ _ (hp x) (hp y) (hp (x+y)) }

  exact ⟨b,u,vectorCubicRepNormalized e b R hr hrb,
    vectorCubicRepNormalized e u P hp (fun _ => rfl),vectorPlaneTripleRep e C₀ P hp u (fun _ => rfl)⟩
#print axioms vectorCubicPair
end Q484.HeightFull
