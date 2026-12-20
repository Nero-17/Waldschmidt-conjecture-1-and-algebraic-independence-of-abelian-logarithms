import Q484.HeightFull.VectorProjectiveInfinity
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange
open Q484.Projection.ProjectiveChart Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) (l : ℂ →+ A.pointsOver ℂ)
    (X Y : ℂ → ℂ)

theorem vectorPlaneInfinity (L : PeriodPair)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hz) = ![X z,Y z / 2,1]) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (l t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (l t) h = ![2 * X t / Y t,1,2 / Y t] := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
    eventually_mem_nhdsWithin] with t ht nt
  have hz : t ∉ L.lattice := fun hm => ht ⟨hm,nt⟩
  exact vectorProjectiveInfinity e (l t) (X t) (Y t) (mem t hz) (coords t hz)

theorem vectorPlaneCoordinates (L : PeriodPair)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1]) :
    ∃ h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 (l 0) h₀ = ![0,1,0] ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
        ∃ h : (l t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
          pivotRatios e 1 (l t) h = ![2 * X t / Y t,1,2 / Y t] := by
  obtain ⟨h₀,p₀⟩ := vectorProjectiveOrigin e (l 0) hx hz
  exact ⟨h₀,p₀,vectorPlaneInfinity e l X Y L mem coords⟩

#print axioms vectorPlaneCoordinates
end Q484.HeightFull
