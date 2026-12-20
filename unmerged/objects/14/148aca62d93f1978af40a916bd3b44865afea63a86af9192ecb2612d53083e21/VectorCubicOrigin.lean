import Q484.HeightFull.VectorCubicEquiv
import Q484.HeightFull.VectorCubicLaw
import Q484.Geometry.Statement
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
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ] [DecidableEq ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem vectorCubicOrigin [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

    (coord : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      vectorCubicCases (C₀).a₄ P.val Q.val R.val)
    :
    pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U K 1 ∧
    pointSupport A.variety A.origin ∉ e ⁻¹ᵁ U K 2 := by
  have ha : (C₀).a₁ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁]
  have hb : (C₀).a₂ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₂]
  have hc : (C₀).a₃ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₃]

  obtain ⟨u,rep⟩ := vectorCubicEquiv (F:=F) e W he image h₁ h₂ h₃
    (vectorCubicLaw e C₀ ha hb hc coord)
  let y : A.pointsOver ℂ := 0
  obtain ⟨P,hP,i,hi,hc⟩ := rep y
  rw [show y = 0 from rfl,map_zero] at hP
  change Point.toAffine C₀ P.val = 0 at hP
  have hz : P.val 2 = 0 := by
    by_contra hn
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff C₀ _).mpr P.property) hn] at hP
    contradiction
  have hn : P.val i ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    rw [hc j,h,zero_mul]
    rfl
  have off (k : Fin 3) (hk : P.val k = 0) :
      y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K k := by
    intro hm
    exact mul_ne_zero hn ((affineCoord_ne (L := ℂ) (K := K) (I := Fin 3)
      (y.toMul.left ≫ e) i hi k).mpr hm) ((hc k).symm.trans hk)

  have hx := off 0 (X_eq_zero_of_Z_eq_zero P.property.2 hz)
  have hz' := off 2 hz
  obtain ⟨hy,_⟩ := vectorProjectiveOrigin e y hx hz'
  have key : y.toMul.left (⊥ : PrimeSpectrum ℂ) = pointSupport A.variety A.origin := by
    change (0 : A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) = _
    rw [← map_zero (A.extend ℂ)]
    change A.origin.left ((fieldSpecMap K ℂ) (⊥ : PrimeSpectrum ℂ)) = A.origin.left _
    exact congrArg A.origin.left (Subsingleton.elim (α:=PrimeSpectrum K) _ _)
  rw [← key]
  exact ⟨hy,hz'⟩
#print axioms vectorCubicOrigin
end Q484.HeightFull
