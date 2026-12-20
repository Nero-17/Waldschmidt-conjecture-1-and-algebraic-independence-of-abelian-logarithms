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

theorem vectorArchProjection [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

    (coord : ∀ x y : A.pointsOver ℂ, ∀ P Q R : ellipticTriple C₀,
      Normalized (L := ℂ) (K := K) (I := Fin 3) (x.toMul.left ≫ e) P.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) Q.val →
      Normalized (L := ℂ) (K := K) (I := Fin 3) ((x+y).toMul.left ≫ e) R.val →
      vectorCubicCases (C₀).a₄ P.val Q.val R.val)
    
    (exp : ℂ →+ (C₀).toAffine.Point) (surj : Function.Surjective exp)
    (L : PeriodPair) (kernel : ∀ z, exp z = 0 ↔ z ∈ L.lattice)
    (aff : ∀ z ∉ L.lattice, ∃ h, exp z = .some (L.weierstrassP z) (L.derivWeierstrassP z/2) h) :
    ∃ l : ℂ →+ A.pointsOver ℂ, Function.Surjective l ∧
      (∀ z, l z = 0 ↔ z ∈ L.lattice) ∧
      (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0 ∧
      (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2 ∧
      ∃ mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) =
          ![L.weierstrassP z,L.derivWeierstrassP z / 2,1] := by
  have ha : (C₀).a₁ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁]
  have hb : (C₀).a₂ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₂]
  have hc : (C₀).a₃ = 0 := by simp [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₃]

  obtain ⟨u,rep⟩ := vectorCubicEquiv (F:=F) e W he image h₁ h₂ h₃
    (vectorCubicLaw e C₀ ha hb hc coord)
  let l : ℂ →+ A.pointsOver ℂ := u.symm.toAddMonoidHom.comp exp
  have eq (z : ℂ) : l z = 0 ↔ exp z = 0 := map_eq_zero_iff _ u.symm.injective
  have lk (z : ℂ) := (eq z).trans (kernel z)
  obtain ⟨hx,hz',mem,coord⟩ := vectorProjectiveRealization e C₀ u rep L l
      L.weierstrassP L.derivWeierstrassP (by
    intro z hn
    obtain ⟨p,hp⟩ := aff z hn
    exact ⟨p,(u.apply_symm_apply (exp z)).trans hp⟩)
  exact ⟨l,u.symm.surjective.comp surj,lk,hx,hz',mem,coord⟩
#print axioms vectorArchProjection
end Q484.HeightFull
