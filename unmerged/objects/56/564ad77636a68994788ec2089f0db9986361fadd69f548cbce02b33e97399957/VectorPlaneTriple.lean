import Q484.HeightFull.VectorProjectiveRealization
import Q484.HeightFull.VectorAffineCubic
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve.Projective ℂ)

theorem vectorPlaneTriple
    (eq : ∀ (y : A.pointsOver ℂ) (i : Fin 3) (hi : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i),
      W.Equation (pivotRatios e i y hi)) :
    ∃ P : A.pointsOver ℂ → ellipticTriple W, ∀ y,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val := by
  choose v hv using fun y : A.pointsOver ℂ =>
    normalized_exists (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e)
  have hp (y : A.pointsOver ℂ) : v y ≠ 0 ∧ W.Equation (v y) := by
    obtain ⟨i,hi⟩ := (hv y).unit
    have hn : v y i ≠ 0 := hi.trans_ne one_ne_zero
    have hm := ((hv y).mem i).mp hn
    refine ⟨fun h => hn (congrFun h i),?_⟩
    have he : v y = pivotRatios e i y hm := by
      funext j
      have hc := (hv y).chart i hm j
      rw [hi,one_mul] at hc
      exact hc.trans (chartEval (X := A.variety) (L := ℂ) e i y.toMul hm j).symm
    rw [he]
    exact eq y i hm
  exact ⟨fun y => ⟨v y,hp y⟩,hv⟩

theorem vectorPlaneTripleRep [DecidableEq ℂ] [W.IsElliptic]
    (P : A.pointsOver ℂ → ellipticTriple W)
    (hp : ∀ y : A.pointsOver ℂ, Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val)
    (u : A.pointsOver ℂ ≃+ W.toAffine.Point) (hu : ∀ y, tripleToAffine W (P y) = u y)
    (y : A.pointsOver ℂ) :
    ∃ Q : ellipticTriple W, tripleToAffine W Q = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, Q.val j = Q.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j := by
  obtain ⟨i,hi⟩ := (hp y).unit
  have hm := ((hp y).mem i).mp (hi.trans_ne one_ne_zero)
  exact ⟨P y,hu y,i,hm,(hp y).chart i hm⟩

#print axioms vectorPlaneTriple
#print axioms vectorPlaneTripleRep
end Q484.HeightFull

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
theorem vectorCubicTriple {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve K)
    (eq : VectorCubic e W) :
    ∃ P : A.pointsOver ℂ → ellipticTriple (W.map (algebraMap K ℂ)).toProjective,
      ∀ y, Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val := by
  apply vectorPlaneTriple
  intro y i hi
  have he := congrArg (ambientEval (e ⁻¹ᵁ U K i) y.toMul hi)
    ((WeierstrassCurve.Projective.equation_iff _).mp (eq i))
  apply (WeierstrassCurve.Projective.equation_iff _).mpr
  simp only [map_add,map_sub,map_mul,map_pow,map_zero,WeierstrassCurve.map,
    AlgHom.commutes] at he
  exact he
#print axioms vectorCubicTriple
end Q484.HeightFull
