import Q484.HeightFull.VectorChordCharts
import Q484.HeightFull.VectorChordAnalytic
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (u : ℂ →+ A.pointsOver ℂ)
    {S H X Y ζ : ℂ → ℂ} (d : SlopeDisc S H X Y ζ ⊤)
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1])

include d coords in
theorem vectorChartAffine (b : ℂ → E.ambientPoints ℂ)
    (hb : ∀ z (hz : S z ≠ 0), b z = sectionValueAt E e s 2 (u z) (mem z hz))
    (z : ℂ) (hz : S z ≠ 0) : VectorChartAt E e s u 2 b z := by
  obtain ⟨hx,hy⟩ := vectorChordAffine d z hz
  refine ⟨fun t => ![X t,Y t / 2,1],?_,?_⟩
  · intro j
    fin_cases j
    · exact hx
    · exact hy.div analyticAt_const (by norm_num : (2:ℂ) ≠ 0)
    · exact analyticAt_const
  · filter_upwards [(d.ds z trivial hz).continuousAt.eventually_ne hz] with t ht
    exact ⟨mem t ht,hb t ht,(coords t ht).symm⟩

include d coords in
theorem vectorChartAffineExists :
    ∃ b : ℂ → E.ambientPoints ℂ,
      (∀ z (hz : S z ≠ 0), b z = sectionValueAt E e s 2 (u z) (mem z hz)) ∧
      ∀ z, S z ≠ 0 → VectorChartAt E e s u 2 b z := by
  classical
  let b := fun z => if h : S z ≠ 0 then sectionValueAt E e s 2 (u z) (mem z h) else 0
  have hb : ∀ z (hz : S z ≠ 0), b z = sectionValueAt E e s 2 (u z) (mem z hz) :=
    fun z hz => dif_pos hz
  exact ⟨b,hb,vectorChartAffine E e s u d mem coords b hb⟩

#print axioms vectorChartAffine
#print axioms vectorChartAffineExists
end Q484.HeightFull
