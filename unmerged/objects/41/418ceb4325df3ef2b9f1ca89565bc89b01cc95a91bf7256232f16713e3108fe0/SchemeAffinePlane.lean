import Q484.HeightComplex.SchemeAffineModel
import Q484.Height.ComplexEmbedding
import Q484.AddChange.Pivot
import Q484.Local.HyperplaneChart
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.Local
open Q484.Projection.ProjectiveChart WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem schemeAffinePlane {K F : Type} [Field K] [Field F] [Algebra K F] [DecidableEq F]
    [Algebra F ℂ] [Algebra K ℂ] [IsScalarTower K F ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (W : WeierstrassCurve.Affine K)
    (φ : A.pointsOver F →+ Point (W.baseChange F))
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)

    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (X Y : ℂ → ℂ)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (u : ℂ →+ Point ((W.baseChange F).baseChange ℂ))
    (aff : ∀ z ∉ L.lattice, ∃ h, u z = Point.some (X z) (Y z/2) h)
    (zero : ∀ z ∈ L.lattice, u z = 0)
    (compat : ∀ (v : A.pointsOver F) z,
      l z = restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom K F ℂ)) v →
      complexPointEmbedding W F (φ v) = u z) :
    (0 : A.pointsOver F).toMul.left (⊥ : PrimeSpectrum F) ∉ e ⁻¹ᵁ U K 2 ∧
    ∀ v : A.pointsOver F, ∀ x y h, φ v = Point.some x y h →
      ∃ hv : v.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2,
        sectionValue _ (hyperplaneEq e 2 0) v.toMul.left hv = x ∧
        sectionValue _ (hyperplaneEq e 2 1) v.toMul.left hv = y := by
  let σ := IsScalarTower.toAlgHom K F ℂ
  let r := restrictPoints A.variety (changeArrow σ)
  constructor
  · intro h
    apply hz
    rw [map_zero,← map_zero r]
    exact (change_mem σ _ (0 : A.pointsOver F).toMul).mpr h
  intro v x y h hp
  obtain ⟨z,hzv⟩ := surj (r v)
  have eq := compat v z hzv
  rw [hp] at eq
  have hn : z ∉ L.lattice := by
    intro hm
    rw [zero z hm] at eq
    cases eq
  obtain ⟨hh,hu⟩ := aff z hn
  rw [hu] at eq
  have xy : σ x = X z ∧ σ y = Y z / 2 := Point.some.inj eq
  have hm := mem z hn
  have hc := coords z hn
  rw [hzv] at hm
  have hv := (change_mem σ _ v.toMul).mp hm
  have hc' : pivotRatios e 2 (r v) hm = ![X z,Y z / 2,1] := by
    exact (show ∀ (b : A.pointsOver ℂ) (hb : b.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2),
      l z = b → pivotRatios e 2 b hb = ![X z,Y z / 2,1] from by
        intro b hb he
        subst b
        exact hc) _ hm hzv
  refine ⟨hv,σ.injective ?_,σ.injective ?_⟩
  · exact (change_eval σ _ v.toMul hv hm (hyperplaneEq e 2 0)).trans
      ((congrFun hc' 0).trans xy.1.symm)
  · exact (change_eval σ _ v.toMul hv hm (hyperplaneEq e 2 1)).trans
      ((congrFun hc' 1).trans xy.2.symm)

#print axioms schemeAffinePlane
end Q484.Height

