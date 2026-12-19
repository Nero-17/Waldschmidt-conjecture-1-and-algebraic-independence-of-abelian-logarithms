import Q484.HeightFull.VectorLocalRegular
import Q484.HeightFull.VectorCorrectedActual
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection
open Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem vectorLocalChord {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (eta : ℂ → ℂ) (oz : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (pz : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + eta a)
    (az : ∀ z ∉ L.lattice, AnalyticAt ℂ ζ z)
    (mem : ∀ y : A.pointsOver ℂ, y ≠ 0 → y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hz : S z ≠ 0),
      pivotRatios e 2 (l z) (mem _ (mt (zeroes z).mpr hz)) = ![X z,Y z / 2,1])
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    (near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y z ≠ 0 →
      ∃ h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (l z) h = ![2 * X z / Y z,1,2 / Y z])
    (j : standardObject A e 2 ⟶ standardObject A e 2)
    (hj : j ≫ standardMap A e 2 = (standardMap A e 2)⁻¹)
    (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total)
    (hc : c ≠ 0) (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (ho : j ≫ t 2 = (t 2)⁻¹)
    (tr : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      vectorLocalValue E e t 2 (l z) - vectorLocalValue E e t 1 (l z) =
        vectorPairMap E (algebraMap K ℂ) c (f z + 1 / (-2 * X z / Y z))) :
    let i := vectorPairMap E (algebraMap K ℂ) c
    let b := vectorLocalAtZero E e t
    Function.Injective i ∧ (∀ v, E.project _ (i v) = 0) ∧
    (∀ x : E.ambientPoints ℂ, E.project _ x = 0 → ∃ v, i v = x) ∧
    (∀ y, E.project _ (b y) = y) ∧
    ∀ z w, l z ≠ 0 → l w ≠ 0 → l (z+w) ≠ 0 →
      b (l z) + b (l w) = b (l (z+w)) - i (coverSlope X Y z w) := by
  intro i b
  obtain ⟨hi,vert,kernel,k,hk,scale,_⟩ := vectorPairScale E (algebraMap K ℂ) c deg hc
  have proj := vectorLocalProject E e t ht mem
  have hb := vectorLocalAtZero_ne E e t
  have hm := fun z (hz : S z ≠ 0) => mem (l z) (mt (zeroes z).mpr hz)
  refine ⟨hi,vert,kernel,proj,?_⟩
  exact vectorCorrectedActual h d L l zeroes lat b i (E.project _) hi vert proj kernel
    (fun z => vectorLocalValue E e t 1 (l z)) eta
    (vectorLocalOdd E e t L l zeroes lat b hb hm j hj ho) oz pz az
    (vectorLocalTransition E e t l zeroes b hb d i (fun z => -2 * X z / Y z) tr)
    (vectorLocalRegular E e t L l zeroes lat b hb hm deg he ht d h.simple i _ hk scale
      coords h₀ p₀ near)

#print axioms vectorLocalChord
end Q484.HeightFull
