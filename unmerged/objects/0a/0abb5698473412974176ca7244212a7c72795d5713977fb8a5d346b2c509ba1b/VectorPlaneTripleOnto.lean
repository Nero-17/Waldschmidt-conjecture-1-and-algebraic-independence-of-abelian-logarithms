import Q484.HeightFull.VectorPlaneOnto
import Q484.HeightFull.VectorPlaneTriple
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve WeierstrassCurve.Projective
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ] [DecidableEq ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorPlaneTripleOnto [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (hz : (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (P : A.pointsOver ℂ → ellipticTriple C₀)
    (hp : ∀ y : A.pointsOver ℂ, Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) (P y).val) :
    Function.Surjective (fun y => tripleToAffine C₀ (P y)) := by
  intro Q
  cases Q with
  | zero =>
    have h : (P 0).val 2 = 0 := not_ne_iff.mp (fun hn => hz (((hp 0).mem 2).mp hn))
    refine ⟨0,?_⟩
    change Point.toAffine C₀ (P 0).val = _
    rw [Point.toAffine_of_Z_eq_zero h]
    rfl
  | some x y hxy =>
    have eq := (WeierstrassCurve.Affine.equation_iff _ _).mp hxy.1
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero,
      zero_mul,add_zero,← IsScalarTower.algebraMap_apply K F ℂ] at eq
    obtain ⟨t,ht,hc⟩ := vectorPlaneOnto e W.a₄ W.a₆ he image x y eq
    have hn := ((hp t).mem 2).mpr ht
    have coord (j : Fin 3) : (P t).val j / (P t).val 2 = ![x,y,1] j := by
      rw [(hp t).chart 2 ht j,mul_div_cancel_left₀ _ hn]
      exact (chartEval e 2 t.toMul ht j).symm.trans (congrFun hc j)
    refine ⟨t,?_⟩
    change Point.toAffine C₀ (P t).val = _
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff C₀ _).mpr (P t).property) hn,
      WeierstrassCurve.Affine.Point.some.injEq]
    exact ⟨coord 0,coord 1⟩

#print axioms vectorPlaneTripleOnto
end Q484.HeightFull
