import Q484.HeightFull.VectorChordCharts
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} (E : VectorExtension A)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (he : e ≫ projection I K = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (u : ℂ →+ A.pointsOver ℂ)

include he hs in
theorem vectorChordSites (T : E.ambientPoints ℂ → ℂ) (d : Fin E.degree) (c : ℂ)
    (read : ∀ x, T (E.ambientKernel ℂ x) = c * x d)
    (L : PeriodPair) {a b : I} {f r : ℂ → E.ambientPoints ℂ}
    (std : ∀ z ∉ L.lattice, VectorChartAt E e s u a f z)
    (origin : VectorChartAt E e s u b r 0) :
    (∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
      AnalyticAt ℂ (fun t => T (f t + f w - f (t+w))) z) ∧
    (∀ w ∉ L.lattice, AnalyticAt ℂ (fun t => T (r t + f w - f (t+w))) 0) ∧
    ∀ w ∉ L.lattice, AnalyticAt ℂ (fun t => T (f t + f w - r (t+w))) (-w) := by
  refine ⟨fun w hw z hz hzw => vectorChordCharts E e he s hs u T d c read
    (std z hz) (std w hw) (std _ hzw),?_,?_⟩
  · intro w hw
    exact vectorChordCharts E e he s hs u T d c read origin (std w hw) (std _ (by simpa using hw))
  · intro w hw
    exact vectorChordCharts E e he s hs u T d c read (std _ (by simpa using hw)) (std w hw)
      (by simpa using origin : VectorChartAt E e s u b r (-w+w))
#print axioms vectorChordSites
end Q484.HeightFull
