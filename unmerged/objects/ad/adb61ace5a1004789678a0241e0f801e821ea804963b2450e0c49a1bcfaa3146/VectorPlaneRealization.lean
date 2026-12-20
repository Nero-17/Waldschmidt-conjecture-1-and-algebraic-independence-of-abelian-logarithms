import Q484.HeightFull.VectorPlaneDescent
import Q484.HeightFull.VectorPlaneParity
import Q484.HeightFull.VectorPlaneAffine
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)

attribute [local instance] MvPolynomial.weightedGradedAlgebra
open Q484.Height Q484.Height.MarkedProjection
theorem vectorPlaneRealization (univ : E.universal) (deg : E.degree = 1)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    [Algebra K ℂ] (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ) (surj : Function.Surjective l)
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (a₄ a₆ : K)
    (curve : ∀ z ∉ L.lattice, (Y z/2)^2 = X z^3 + algebraMap K ℂ a₄ * X z + algebraMap K ℂ a₆) :
    VectorAffineModel e ![0,0,0,a₄,a₆] ∧
    ∃ (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total) (k : Fin E.degree),
    c ≠ 0 ∧ (∀ k, t k ≫ E.projection = standardMap A e k) ∧
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      ∀ [Algebra K ℂ]
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z) (inj : Function.Injective periods)
    (surj : Function.Surjective l)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1]),
    let i := vectorPairMap E (algebraMap K ℂ) c
    let b := vectorLocalAtZero E e t
    ∃ expV : (ℂ × ℂ) →+ E.ambientPoints ℂ,
      (∀ v, expV (0,v) = 0 → v = 0) ∧
      (∀ v, expV (periods v,quasi v) = 0) ∧
      (∀ z w, expV (z,w) = 0 ↔ ∃ v, periods v = z ∧ quasi v = w) ∧
      (∀ z w, E.project _ (expV (z,w)) = l z) ∧
      (∀ z w, l z ≠ 0 → expV (z,w + ζ z) = b (l z) + i w) ∧
      ∀ z w, l z ≠ 0 →
      ∃ hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (z,w)).toMul hy b₀ = w - ζ z := by
  obtain ⟨_,_,_,_,_,evenX,oddY⟩ := vectorPlaneParity h d L (fun z => (zeroes z).trans (lat z))
    (fun z hz => (exactness z).mp ((lat z).mpr hz))
  have ker := fun z hm => (lat z).mpr hm
  refine ⟨vectorPlaneAffine e he l surj L ker hz X Y mem coords a₄ a₆ curve,?_⟩
  obtain ⟨c,t,k,hc,ht,b₀,val,unif⟩ := vectorPlaneDescent E e univ deg he L l surj ker evenX oddY
    hx hz mem coords a₄ a₆ curve
  refine ⟨c,t,k,hc,ht,b₀,val,?_⟩
  intro inst S D X Y ζ periods quasi h d L l zeroes lat exactness inj surj hx hz mem coords
  obtain ⟨eta,oz,pz,az,simple,evenX,oddY⟩ := vectorPlaneParity h d L (fun z => (zeroes z).trans (lat z))
    (fun z hz => (exactness z).mp ((lat z).mpr hz))
  exact unif h d L l zeroes lat exactness inj eta oz pz az surj simple evenX oddY hx hz mem coords
#print axioms vectorPlaneRealization
end Q484.HeightFull
