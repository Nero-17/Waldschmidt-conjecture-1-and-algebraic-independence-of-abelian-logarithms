import Q484.HeightFull.MarkedUniformContinuous
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open Q484.Local Q484.Main
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1500000

theorem markedLocalCharts {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (u : ℂ →+ A.pointsOver ℂ)
    {S H X Y ζ : ℂ → ℂ} (d : SlopeDisc S H X Y ζ ⊤)
    (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (mem : ∀ z, S z ≠ 0 → (u z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (u z) (mem z hz) = ![X z,Y z / 2,1])
    (h₀ : (u 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (u 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (u t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (u t) h = ![2 * X t / Y t,1,2 / Y t])
    {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
    (O : ℂ → A.variety.left.Opens)
    (a : ∀ x, vectorOpen A (O x) ⟶ T)
    (r : ℂ → ℂ → schemePoints T (Over.mk (fieldSpecMap K ℂ)))
    (point : ∀ x, (u x).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O x)
    (sec : ∀ x z, ∀ y : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (O x),
      y ≫ vectorOpenMap A (O x) = (u z).toMul → r x z = Additive.ofMul (y ≫ a x)) :
    ∀ x, ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A (O x)),
      (∀ f, AnalyticAt ℂ (fun z => ev (y z) f) x) ∧
      ∀ᶠ z in 𝓝 x, y z ≫ vectorOpenMap A (O x) = (u z).toMul ∧
        r x z = Additive.ofMul (y z ≫ a x) := by
  intro x
  obtain ⟨y,ha,hy⟩ := markedAffineAt u (fun z => markedAffineStandard e he u z
    (markedPivotAt e u d simple zeroes mem coords h₀ p₀ near z)) x (O x) (point x)
  exact ⟨y,ha,hy.mono fun z hz => ⟨hz,sec x z _ hz⟩⟩
#print axioms markedLocalCharts
end Q484.HeightFull
