import Q484.HeightFull.VectorNormalizedPlane
import Q484.HeightFull.VectorLocalScaled
import Q484.HeightFull.VectorPlaneGenerate
import Q484.HeightFull.VectorPlaneCover
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [CharZero K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)

attribute [local instance] MvPolynomial.weightedGradedAlgebra
open Q484.Height Q484.Height.MarkedProjection
theorem vectorPlaneUniform (univ : E.universal) (deg : E.degree = 1)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    {S D X Y ζ : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S D X Y ζ ⊤)
    (L : PeriodPair) (l : ℂ →+ A.pointsOver ℂ)
    (zeroes : ∀ z, S z = 0 ↔ l z = 0) (lat : ∀ z, l z = 0 ↔ z ∈ L.lattice)
    (exactness : ∀ z, l z = 0 ↔ ∃ v, periods v = z) (inj : Function.Injective periods)
    (eta : ℂ → ℂ) (oz : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (pz : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + eta a)
    (az : ∀ z ∉ L.lattice, AnalyticAt ℂ ζ z)
    (surj : Function.Surjective l) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (hx : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0)
    (hz : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 2)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (coords : ∀ z (hn : z ∉ L.lattice), pivotRatios e 2 (l z) (mem z hn) = ![X z,Y z / 2,1])
    (a₄ a₆ : K) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    w*h = s^3 →
    ∃ (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total) (k : Fin E.degree),
    c ≠ 0 ∧ (∀ k, t k ≫ E.projection = standardMap A e k) ∧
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
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  intro s w h₁ eqw
  have hV := (vectorOriginDomain O (hyperplane_affine e 1) h₁).2.1
  obtain ⟨h₀,p₀,near⟩ := vectorPlaneCoordinates e l X Y L hx hz mem coords
  obtain ⟨cover,hinv⟩ := vectorPlaneCover e l surj L (fun z hm => (lat z).mpr hm) h₀ evenX oddY
    (fun z hm => ⟨mem z hm,coords z hm⟩)
  obtain ⟨j,c,t,hj,hc,ht,ho,tr⟩ := vectorNormalizedPlane E e univ deg he cover hinv l d simple
    h₀ p₀ near L evenX oddY mem a₄ a₆ hV rfl eqw
  let k : Fin E.degree := ⟨0,by omega⟩
  have m : ∀ y : A.pointsOver ℂ, y ≠ 0 → y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 := by
    intro y hy
    obtain ⟨z,rfl⟩ := surj y
    exact mem z (mt (lat z).mpr hy)
  refine ⟨c,t,k,hc,ht,?_⟩
  exact vectorLocalUniformScaled E deg e he h d L l zeroes lat exactness inj eta oz pz az m
    (fun z hn => coords z (mt (lat z).mpr (mt (zeroes z).mpr hn))) h₀ p₀ near j hj c t k hc ht ho tr
#print axioms vectorPlaneUniform
end Q484.HeightFull
