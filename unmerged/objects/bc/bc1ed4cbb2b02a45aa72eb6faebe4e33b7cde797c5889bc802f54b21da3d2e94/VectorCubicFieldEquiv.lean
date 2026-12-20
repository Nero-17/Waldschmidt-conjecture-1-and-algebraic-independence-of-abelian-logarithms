import Q484.HeightFull.VectorCubicValue
import Q484.HeightFull.VectorPlaneTripleInj
import Q484.HeightFull.VectorCubicField
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K F : Type} [Field K] [NormedField F] [Algebra K F]
    [DecidableEq F] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => (W.baseChange F).toProjective

theorem vectorFieldTriple (W : WeierstrassCurve.Projective F)
    (eq : ∀ (y : A.pointsOver F) (i : Fin 3) (hi : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K i),
      W.Equation (pivotRatios e i y hi)) :
    ∃ P : A.pointsOver F → ellipticTriple W, ∀ y,
      Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val := by
  choose v hv using fun y : A.pointsOver F =>
    normalized_exists (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e)
  have hp (y : A.pointsOver F) : v y ≠ 0 ∧ W.Equation (v y) := by
    obtain ⟨i,hi⟩ := (hv y).unit
    have hn : v y i ≠ 0 := hi.trans_ne one_ne_zero
    have hm := ((hv y).mem i).mp hn
    refine ⟨fun h => hn (congrFun h i),?_⟩
    have he : v y = pivotRatios e i y hm := by
      funext j
      have hc := (hv y).chart i hm j
      rw [hi,one_mul] at hc
      exact hc.trans (chartEval (X := A.variety) (L := F) e i y.toMul hm j).symm
    rw [he]
    exact eq y i hm
  exact ⟨fun y => ⟨v y,hp y⟩,hv⟩

theorem vectorCubicFieldEquiv [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

    (law : ∀ x y : A.pointsOver F, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := F) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := F) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      tripleToAffine C₀ R = tripleToAffine C₀ P + tripleToAffine C₀ Q) :
    ∃ u : A.pointsOver F ≃+ (C₀).toAffine.Point, ∀ y : A.pointsOver F,
      ∃ Q : ellipticTriple C₀, Normalized (L := F) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val ∧
        tripleToAffine C₀ Q = u y := by
  have ha : (C₀).a₁ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁]
  have hb : (C₀).a₂ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₂]
  have hc : (C₀).a₃ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₃]
  have hd : (C₀).a₄ = algebraMap K F W.a₄ := rfl
  have hf : (C₀).a₆ = algebraMap K F W.a₆ := rfl
  obtain ⟨P,hp⟩ := vectorFieldTriple e C₀
    (vectorCubicEquation e he W.a₄ W.a₆ image C₀ ha hb hc hd hf)
  have hi := vectorPlaneTripleInj e he C₀ P hp
  have hs := vectorCubicField (F:=F) e W he image h₁ h₂ h₃ P hp
  let u : A.pointsOver F ≃+ (C₀).toAffine.Point :=
    { Equiv.ofBijective (fun y => tripleToAffine C₀ (P y)) ⟨hi,hs⟩ with
      map_add' := fun x y => law x y _ _ _ (hp x) (hp y) (hp (x+y)) }
  exact ⟨u,fun y => ⟨P y,hp y,rfl⟩⟩
#print axioms vectorCubicFieldEquiv
end Q484.HeightFull

