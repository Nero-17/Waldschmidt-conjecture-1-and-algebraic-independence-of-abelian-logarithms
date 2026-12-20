import Q484.HeightFull.VectorLocalChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.Height.MarkedProjection
open Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem vectorLocalUniform {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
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
    (hc : c ≠ 0) (ht : ∀ k, t k ≫ E.projection = standardMap A e k)
    (ho : j ≫ t 2 = (t 2)⁻¹)
    (tr : ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      vectorLocalValue E e t 2 (l z) - vectorLocalValue E e t 1 (l z) =
        vectorPairMap E (algebraMap K ℂ) c (f z + 1 / (-2 * X z / Y z))) :
    let i := vectorPairMap E (algebraMap K ℂ) c
    let b := vectorLocalAtZero E e t
    ∃ expV : (ℂ × ℂ) →+ E.ambientPoints ℂ, (∀ v, expV (0,v) = 0 → v = 0) ∧
      (∀ v, expV (periods v,quasi v) = 0) ∧
      (∀ z w, expV (z,w) = 0 ↔ ∃ v, periods v = z ∧ quasi v = w) ∧
      (∀ z w, E.project _ (expV (z,w)) = l z) ∧
      ∀ z w, l z ≠ 0 → expV (z,w + ζ z) = b (l z) + i w := by
  intro i b
  obtain ⟨hi,vert,_,proj,chord⟩ := vectorLocalChord E deg e he h d L l zeroes lat eta
    oz pz az mem coords h₀ p₀ near j hj c t hc ht ho tr
  exact vectorUniformChart h d l exactness zeroes inj b i (E.project _) hi vert proj
    (by simp [b,vectorLocalAtZero]) chord

theorem vectorUniformChangeBase {A B G : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup G] (F : B ≃+ A) (l : ℂ →+ B) (u : ℂ →+ A)
    (hl : ∀ z, F (l z) = u z) (π : G →+ A) (s : A → G) (i : ℂ →+ G) (ζ : ℂ → ℂ)
    (expV : (ℂ × ℂ) →+ G)
    (proj : ∀ z w, π (expV (z,w)) = u z)
    (chart : ∀ z w, u z ≠ 0 → expV (z,w + ζ z) = s (u z) + i w) :
    (∀ z w, (F.symm.toAddMonoidHom.comp π) (expV (z,w)) = l z) ∧
    ∀ z w, l z ≠ 0 → expV (z,w + ζ z) = (s ∘ F) (l z) + i w := by
  constructor
  · intro z w
    change F.symm (π (expV (z,w))) = l z
    rw [proj,← hl,F.symm_apply_apply]
  · intro z w hz
    rw [Function.comp_apply,hl]
    apply chart
    rw [← hl]
    exact (map_ne_zero_iff F F.injective).mpr hz

#print axioms vectorLocalUniform
#print axioms vectorUniformChangeBase
end Q484.HeightFull
