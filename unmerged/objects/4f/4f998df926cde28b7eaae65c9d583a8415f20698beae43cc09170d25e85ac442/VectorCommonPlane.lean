import Q484.HeightFull.VectorOverlapNonempty
import Q484.HeightFull.VectorPlaneNear
import Q484.HeightFull.VectorPlaneSmooth
import Q484.HeightFull.VectorCommonAtlas
import Q484.HeightFull.VectorInverseCharts
import Q484.HeightFull.VectorPlaneModel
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
theorem vectorCommonPlane (univ : E.universal) (deg : E.degree = 1)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (cover : (e ⁻¹ᵁ U K 2) ⊔ O = ⊤)
    (hinv : ∀ k : Fin 3, ((𝟙 A.variety)⁻¹).left ⁻¹ᵁ (e ⁻¹ᵁ U K k) =
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin 3) K) (longInverseCoordinate 0 0 k))
    (a₄ a₆ : K) {V : A.variety.left.Opens} (hV : V ≤ O) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    w*h = s^3 →
    ∃ (j : standardObject A e 2 ⟶ standardObject A e 2)
      (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total),
      j ≫ standardMap A e 2 = (standardMap A e 2)⁻¹ ∧ c ≠ 0 ∧
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧ j ≫ t 2 = (t 2)⁻¹ ∧
      ∀ [Algebra K ℂ]
    (l : ℂ →+ A.pointsOver ℂ) {S D X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S D X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (l t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O,
        pivotRatios e 1 (l t) h = ![2 * X t / Y t,1,2 / Y t])
    (L : PeriodPair) (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2),
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        vectorLocalValue E e t 2 (l z) - vectorLocalValue E e t 1 (l z) =
        vectorPairMap E (algebraMap K ℂ) c (f z + 1 / (-2 * X z / Y z)) := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  intro s w h eV eqw
  obtain ⟨j,r,hj,hr,_⟩ := vectorInverseOddCharts e hinv E
  let k : Fin E.degree := ⟨0,by omega⟩
  have cov : (e ⁻¹ᵁ U K 2) ⊔ V = ⊤ := by
    rw [eV]
    exact vectorOriginCover _ O s w h (algebraMap K Γ((O).toScheme,⊤) a₄)
      (algebraMap K Γ((O).toScheme,⊤) a₆) rfl (vectorOpenRatio e 1 2) cover
  have atlas := fun t q ht hq =>
    (vectorPlaneModel E univ k e V cover he t q ht hq
      (vectorOverlapNonempty E univ k _ _ cov t q ht hq) a₄ a₆ eV eqw).choose_spec
  obtain ⟨c,t,hc,ht,_,o₂,tr⟩ := vectorCommonAtlas E e hV deg r hr (j 1) (j 2)
    (hj 1) (hj 2) ((vectorOpenLE A hV).left.appTop s) atlas
  refine ⟨j 2,c,t,hj 2,hc,ht,o₂,?_⟩
  intro inst l S D X Y ζ d simple h₀ p₀ near L evenX oddY mem
  obtain ⟨op,nearV,punct,param⟩ := vectorPlaneNear e l d simple h₀ p₀ near L evenX oddY mem a₄ a₆ hV eV
  have reg := vectorPlaneSmooth e V hV l d simple h₀ p₀ near a₄ a₆ eV (vectorOriginTopGen A e he)
  exact tr l (fun z => -2 * X z / Y z) op nearV punct param reg

#print axioms vectorCommonPlane
end Q484.HeightFull
