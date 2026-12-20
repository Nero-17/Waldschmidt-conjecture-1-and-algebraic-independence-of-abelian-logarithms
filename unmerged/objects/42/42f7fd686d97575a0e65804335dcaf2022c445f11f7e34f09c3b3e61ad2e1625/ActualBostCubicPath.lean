import Q484.HeightFull.VectorCubicInfinity

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Main Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Curve
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K F : Type} [Field K] [Field F] [Algebra K F] [Algebra F ℂ] [Algebra K ℂ]
    [IsScalarTower K F ℂ] [DecidableEq ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (W : WeierstrassCurve.Affine K)
local notation "C₀" => ((W.baseChange F).baseChange ℂ).toProjective

theorem actualBostCubicPath [(C₀).IsElliptic]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet W.a₄ W.a₆))
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (exp : ℂ →+ (C₀).toAffine.Point) (L : PeriodPair)
    {S : ℂ → ℂ} (zeros : ∀ z, S z = 0 ↔ z ∈ L.lattice)
    (aff : ∀ z ∉ L.lattice, ∃ h, exp z =
      .some (L.weierstrassP z) (L.derivWeierstrassP z/2) h) :
    ∃ (path : ℂ → A.pointsOver ℂ)
      (mem : ∀ z, S z ≠ 0 → (path z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2),
      ∀ z hz, pivotRatios e 2 (path z) (mem z hz) =
        ![L.weierstrassP z,L.derivWeierstrassP z/2,1] := by
  classical
  have lift (z : ℂ) (hz : S z ≠ 0) :
      ∃ (t : A.pointsOver ℂ) (ht : t.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2),
        pivotRatios e 2 t ht = ![L.weierstrassP z,L.derivWeierstrassP z/2,1] := by
    obtain ⟨p,_⟩ := aff z (mt (zeros z).mpr hz)
    have eq := (WeierstrassCurve.Affine.equation_iff _ _).mp p.1
    simp only [WeierstrassCurve.baseChange,WeierstrassCurve.map,h₁,h₂,h₃,map_zero,
      zero_mul,add_zero,← IsScalarTower.algebraMap_apply K F ℂ] at eq
    exact vectorPlaneOnto e W.a₄ W.a₆ he image _ _ eq
  let path : ℂ → A.pointsOver ℂ := fun z => if hz : S z ≠ 0 then (lift z hz).choose else 0
  have hpath (z : ℂ) (hz : S z ≠ 0) :
      ∃ ht : (path z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (path z) ht = ![L.weierstrassP z,L.derivWeierstrassP z/2,1] := by
    unfold path
    rw [dif_pos hz]
    exact (lift z hz).choose_spec
  exact ⟨path,fun z hz => (hpath z hz).choose,fun z hz => (hpath z hz).choose_spec⟩

#print axioms actualBostCubicPath
end Q484.HeightFull
