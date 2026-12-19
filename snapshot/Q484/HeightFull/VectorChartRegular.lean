import Q484.HeightFull.VectorChordSites
import Q484.HeightFull.VectorChartAffine
import Q484.HeightFull.VectorChartInfinity
import Q484.HeightFull.VectorChordReadScalar

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}

theorem vectorChartRegular (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    {S D X Y ζ : ℂ → ℂ} (d : SlopeDisc S D X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (L : PeriodPair) (u : ℂ →+ A.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0) (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (b : A.pointsOver ℂ → E.ambientPoints ℂ) (r : ℂ → E.ambientPoints ℂ)
    (i : ℂ →+ E.ambientPoints ℂ) (a : ℂ) (ha : a ≠ 0)
    (scale : ∀ c, i c = E.ambientKernel ℂ (fun _ => a*c))
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1])
    (hb : ∀ z (hz : S z ≠ 0), b (u z) = sectionValueAt E e s 2 (u z) (mem z hz))
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    (lift : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      r t = sectionValueAt E e s 1 (u t) h) :
    ∀ T : E.ambientPoints ℂ → ℂ, (∀ x, E.project _ x = 0 → i (T x) = x) →
      (∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
        AnalyticAt ℂ (fun t => T (b (u t) + b (u w) - b (u (t+w)))) z) ∧
      (∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (r z+b (u w)-b (u (z+w)))) 0) ∧
      ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (b (u z)+b (u w)-r (z+w))) (-w) := by
  intro T read
  let j : Fin E.degree := ⟨0,by rw [deg]; decide⟩
  have std : ∀ z ∉ L.lattice, VectorChartAt E e s u 2 (fun t => b (u t)) z := by
    intro z hz
    exact vectorChartAffine E e s u d mem coords (fun t => b (u t)) hb z
      (mt ((zeroes z).trans (lat z)).mp hz)
  exact vectorChordSites E e he s hs u T j a⁻¹
    (vectorChordReadScaled E deg i T a ha scale read j) L std
    (vectorChartInfinity E e s u d simple r h₀ p₀ near lift)

#print axioms vectorChartRegular
end Q484.HeightFull
