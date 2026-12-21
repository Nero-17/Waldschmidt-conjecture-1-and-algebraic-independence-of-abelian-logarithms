import Q484.HeightFull.VectorNormalizedSections
import Q484.HeightFull.VectorChartRegular
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (t : ∀ k, standardObject A e k ⟶ E.total)

noncomputable def vectorLocalAtZero (y : A.pointsOver ℂ) : E.ambientPoints ℂ :=
  if y = 0 then 0 else vectorLocalValue E e t 2 y

theorem vectorLocalAtZero_ne (y : A.pointsOver ℂ) (hy : y ≠ 0) :
    vectorLocalAtZero E e t y = vectorLocalValue E e t 2 y := if_neg hy

theorem vectorLocalProject (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (mem : ∀ y : A.pointsOver ℂ, y ≠ 0 → y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (y : A.pointsOver ℂ) : E.project _ (vectorLocalAtZero E e t y) = y := by
  by_cases hy : y = 0
  · subst y
    simp [vectorLocalAtZero]
  rw [vectorLocalAtZero_ne E e t y hy,vectorLocalValue,dif_pos (mem y hy)]
  exact sectionValueAt_project E e t ht 2 y _

theorem vectorLocalOddPoint (j : standardObject A e 2 ⟶ standardObject A e 2)
    (hj : j ≫ standardMap A e 2 = (standardMap A e 2)⁻¹)
    (ho : j ≫ t 2 = (t 2)⁻¹)
    (y : A.pointsOver ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) :
    vectorLocalValue E e t 2 (-y) = -vectorLocalValue E e t 2 y := by
  let x := Q484.Local.chartPull (ambientEval _ y.toMul hy)
  have hjx : x ≫ j = Q484.Local.chartPull (ambientEval _ (-y).toMul hn) := by
    apply standardMap_cancel A e 2
    rw [Category.assoc,hj,chartPoint_eq]
    have h := map_neg (restrictPoints A.variety x) (Additive.ofMul (standardMap A e 2))
    change Additive.ofMul (x ≫ (standardMap A e 2)⁻¹) =
      Additive.ofMul (x ≫ standardMap A e 2)⁻¹ at h
    rw [show x ≫ standardMap A e 2 = y.toMul from chartPoint_eq e 2 y hy] at h
    exact Additive.ofMul.injective h
  rw [vectorLocalValue,vectorLocalValue,dif_pos hy,dif_pos hn]
  unfold sectionValueAt
  rw [← hjx,Category.assoc,ho]
  exact map_neg (restrictPoints E.total x) (Additive.ofMul (t 2))

variable {S D X Y ζ : ℂ → ℂ} (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (b : A.pointsOver ℂ → E.ambientPoints ℂ)
    (hb : ∀ y, y ≠ 0 → b y = vectorLocalValue E e t 2 y)
    (mem : ∀ z, S z ≠ 0 → (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)

include zeroes lat hb mem in
theorem vectorLocalOdd (j : standardObject A e 2 ⟶ standardObject A e 2)
    (hj : j ≫ standardMap A e 2 = (standardMap A e 2)⁻¹)
    (ho : j ≫ t 2 = (t 2)⁻¹) (z : ℂ) (hz : z ∉ L.lattice) :
    b (l (-z)) = -b (l z) := by
  have h := mt (lat z).mp hz
  have hn : l (-z) ≠ 0 := by rw [map_neg]; exact neg_ne_zero.mpr h
  have hm := mem (-z) (mt (zeroes _).mp hn)
  rw [map_neg] at hm
  rw [hb _ hn,hb _ h,map_neg]
  exact vectorLocalOddPoint E e t j hj ho _ (mem z (mt (zeroes _).mp h)) hm

include zeroes lat hb in
theorem vectorLocalRegular (deg : E.degree = 1)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (d : SlopeDisc S D X Y ζ ⊤) (simple : ∀ w, S w = 0 → deriv S w ≠ 0)
    (i : ℂ →+ E.ambientPoints ℂ) (a : ℂ) (ha : a ≠ 0)
    (scale : ∀ c, i c = E.ambientKernel ℂ (fun _ => a*c))
    (coords : ∀ z (hz : S z ≠ 0), pivotRatios e 2 (l z) (mem z hz) = ![X z,Y z / 2,1])
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    (near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), Y z ≠ 0 →
      ∃ h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
        pivotRatios e 1 (l z) h = ![2 * X z / Y z,1,2 / Y z]) :
    let r := fun z => vectorLocalValue E e t 1 (l z)
    ∀ T : E.ambientPoints ℂ → ℂ, (∀ x, E.project _ x = 0 → i (T x) = x) →
      (∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
        AnalyticAt ℂ (fun q => T (b (l q) + b (l w) - b (l (q+w)))) z) ∧
      (∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (r z+b (l w)-b (l (z+w)))) 0) ∧
      ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (b (l z)+b (l w)-r (z+w))) (-w) := by
  intro r
  refine vectorChartRegular E deg e he t ht d simple L l zeroes lat b r i a ha scale
    mem coords ?_ h₀ p₀ near (Eventually.of_forall fun _ h => dif_pos h)
  intro z hz
  rw [hb _ (mt (zeroes z).mpr hz)]
  exact dif_pos (mem z hz)

include zeroes hb in
theorem vectorLocalTransition (d : SlopeDisc S D X Y ζ ⊤)
    (i : ℂ →+ E.ambientPoints ℂ) (p : ℂ → ℂ)
    (tr : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      vectorLocalValue E e t 2 (l z) - vectorLocalValue E e t 1 (l z) = i (g z + 1 / p z)) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      b (l z) - vectorLocalValue E e t 1 (l z) = i (g z + 1 / p z) := by
  obtain ⟨g,hg,ev⟩ := tr
  refine ⟨g,hg,?_⟩
  filter_upwards [ev,(hasDerivAt_iff_tendsto_slope.mp d.one).eventually_ne one_ne_zero]
    with z h hn
  have nz : S z ≠ 0 := fun hz => hn (by simp [slope_def_field,d.zero,hz])
  rw [hb _ (mt (zeroes z).mpr nz),h]

#print axioms vectorLocalTransition
#print axioms vectorLocalOdd
#print axioms vectorLocalRegular
#print axioms vectorLocalProject
end Q484.HeightFull
