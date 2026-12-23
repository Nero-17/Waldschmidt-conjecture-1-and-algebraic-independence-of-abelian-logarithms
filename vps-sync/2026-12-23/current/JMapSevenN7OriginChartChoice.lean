import Q484.AddBounds.Origin
import Q484.Local.ChartFraction

open CategoryTheory AlgebraicGeometry Filter Topology
open Q484.Geometry Q484.Projection.ProjectiveChart Q484.Main
open scoped CategoryTheory.MonObj

namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- A single normalized coordinate at the origin controls the chart of the
given analytic family and also gives a chart of the rational identity. -/
theorem n7_origin_chart_choice {I K L R : Type} [Fintype I] [Field K]
    [NontriviallyNormedField L] [Algebra K L] [CommRing R]
    {A : AbelianVariety K} (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    {E : Type} [NormedAddCommGroup E] [NormedSpace L E]
    (S : E → A.pointsOver L) (hS : S 0 = 0)
    (F : Spec (.of R) ⟶ A.variety.left) (ev : E → R →+* L)
    (rep : ∀ x, (S x).toMul.left = Spec.map (CommRingCat.ofHom (ev x)) ≫ F)
    (ha : ∀ a, AnalyticAt L (fun x => ev x a) 0) :
    ∃ j : I,
      (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left (⊥ : PrimeSpectrum K) ∈
        e ⁻¹ᵁ U K j ∧
      (∀ h : inChart ((0 : A.pointsOver L).toMul.left ≫ e) j, ∀ k,
        ‖affineCoord ((0 : A.pointsOver L).toMul.left ≫ e) j h k‖ ≤ 1) ∧
      ∀ᶠ x in 𝓝 (0 : E), inChart ((S x).toMul.left ≫ e) j := by
  obtain ⟨o,ho⟩ := normalized_exists ((0 : A.pointsOver L).toMul.left ≫ e)
  obtain ⟨j,hj⟩ := ho.unit
  obtain ⟨hK,_⟩ := Q484.AddBounds.origin_coordinates e o ho j hj
  have hL := (ho.mem j).mp (by rw [hj]; exact one_ne_zero)
  refine ⟨j,?_,?_,?_⟩
  · have unit : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety) =
        fieldPointArrow K K ≫ A.origin :=
      (MonObj.comp_one (M := A.variety) (fieldPointArrow K K)).symm
    rw [unit]
    change (A.origin.left ≫ e) ((fieldSpecMap K K) (⊥ : PrimeSpectrum K)) ∈ U K j
    rw [Subsingleton.elim ((fieldSpecMap K K) (⊥ : PrimeSpectrum K)) (⊥ : PrimeSpectrum K)]
    exact hK
  · intro h k
    have he := ho.chart j h k
    rw [hj,one_mul] at he
    rw [← he]
    exact ho.bound k
  · let W := (F ≫ e) ⁻¹ᵁ U K j
    have h0 : PrimeSpectrum.comap (ev 0) (⊥ : PrimeSpectrum L) ∈ W := by
      change inChart (Spec.map (CommRingCat.ofHom (ev 0)) ≫ F ≫ e) j
      rw [← Category.assoc,← rep 0,hS]
      exact hL
    obtain ⟨_,b,hb,inside⟩ := Q484.Local.chart_fraction_value (K := L) W 1
      (PrimeSpectrum.comap (ev 0) (⊥ : PrimeSpectrum L)) h0
    have hb0 : ev 0 b ≠ 0 := hb
    have hn : ∀ᶠ x in 𝓝 (0 : E), ev x b ≠ 0 := (ha b).continuousAt.eventually_ne hb0
    filter_upwards [hn] with x hx
    obtain ⟨hy,_⟩ := inside (ev x) hx
    rw [rep x,Category.assoc]
    exact hy

#print axioms n7_origin_chart_choice
end Q484.PackSeven
