import Q484.HeightFull.VectorLocalUniform
import Q484.HeightFull.VectorScaledSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

/-- Choose the regular function over K before choosing any complex embedding. -/
theorem vectorLocalScaled {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total)
    (hc : c ≠ 0) (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (k : Fin E.degree) :
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ b₀ : Γ(E.total.left,V),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      ∀ [Algebra K ℂ] (l : ℂ →+ A.pointsOver ℂ) (ζ : ℂ → ℂ)
        (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ),
      (∀ z w, E.project _ (expV (z,w)) = l z) →
      (∀ z w, l z ≠ 0 → expV (z,w + ζ z) = vectorLocalAtZero E e t (l z) +
        vectorPairMap E (algebraMap K ℂ) c w) →
      ∀ z w, l z ≠ 0 →
      ∀ hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (z,w)).toMul hy b₀ = w - ζ z := by
  intro V
  obtain ⟨b₀,val,recov⟩ := vectorScaledSection E deg e t ht 2 c hc k
  refine ⟨b₀,val,?_⟩
  intro _ l ζ expV proj chart z w hz hy
  have h := chart z (w - ζ z) hz
  rw [sub_add_cancel] at h
  have he : vectorLocalAtZero E e t (l z) =
      sectionValueAt E e t 2 (E.project _ (expV (z,w))) hy := by
    rw [vectorLocalAtZero_ne E e t _ hz,← proj z w]
    exact dif_pos hy
  rw [he] at h
  exact (vectorPairScale E (algebraMap K ℂ) c deg hc).1
    (add_left_cancel ((recov (expV (z,w)) hy).symm.trans h))

#print axioms vectorLocalScaled

open Q484.Height Q484.HeightGrid Q484.AddChange Filter Topology
theorem vectorLocalUniformScaled {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (deg : E.degree = 1)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z) (inj : Function.Injective periods)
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
    (k : Fin E.degree) (hc : c ≠ 0) (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (ho : j ≫ t 2 = (t 2)⁻¹)
    (tr : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      vectorLocalValue E e t 2 (l z) - vectorLocalValue E e t 1 (l z) =
        vectorPairMap E (algebraMap K ℂ) c (f z + 1 / (-2 * X z / Y z))) :
    let i := vectorPairMap E (algebraMap K ℂ) c
    let b := vectorLocalAtZero E e t
    let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K 2)
    ∃ (b₀ : Γ(E.total.left,V)) (expV : (ℂ × ℂ) →+ E.ambientPoints ℂ),
      (∀ (F : Type) [Field F] [Algebra K F] (x : E.ambientPoints F)
        (hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2),
        ambientEval V x.toMul hy b₀ =
          vectorAt E x (sectionValueAt E e t 2 (E.project _ x) hy) k / algebraMap K F (c k) ∧
        x = sectionValueAt E e t 2 (E.project _ x) hy +
          E.ambientKernel F (fun j => algebraMap K F (c j) * ambientEval V x.toMul hy b₀)) ∧
      (∀ v, expV (0,v) = 0 → v = 0) ∧
      (∀ v, expV (periods v,quasi v) = 0) ∧
      (∀ z w, expV (z,w) = 0 ↔ ∃ v, periods v = z ∧ quasi v = w) ∧
      (∀ z w, E.project _ (expV (z,w)) = l z) ∧
      (∀ z w, l z ≠ 0 → expV (z,w + ζ z) = b (l z) + i w) ∧
      ∀ z w, l z ≠ 0 →
      ∃ hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2,
        ambientEval V (expV (z,w)).toMul hy b₀ = w - ζ z := by
  intro i b V
  obtain ⟨b₀,val,read⟩ := vectorLocalScaled E deg e c t hc ht k
  obtain ⟨expV,vert,period,kernel,proj,chart⟩ := vectorLocalUniform E deg e he h d L l zeroes lat
    exactness inj eta oz pz az mem coords h₀ p₀ near j hj c t hc ht ho tr
  refine ⟨b₀,expV,val,vert,period,kernel,proj,chart,?_⟩
  intro z w hz
  have hy : (E.project _ (expV (z,w))).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 := by
    rw [proj]
    exact mem _ hz
  exact ⟨hy,read l ζ expV proj chart z w hz hy⟩

#print axioms vectorLocalUniformScaled
end Q484.HeightFull
