import Q484.HeightFull.VectorOpenNear
import Q484.HeightFull.VectorOpenRatioEq
import Q484.HeightFull.VectorOpenTower

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Filter Topology
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
local notation "O" => (e ⁻¹ᵁ U K 1)

theorem vectorPlaneNear (l : ℂ →+ A.pointsOver ℂ) {S D X Y ζ : ℂ → ℂ}
    (d : SlopeDisc S D X Y ζ ⊤) (simple : ∀ z, S z = 0 → deriv S z ≠ 0)
    (h₀ : (l 0).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O)
    (p₀ : pivotRatios e 1 (l 0) h₀ = ![0,1,0])
    (near : ∀ᶠ t in 𝓝[≠] (0 : ℂ), Y t ≠ 0 →
      ∃ h : (l t).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O,
        pivotRatios e 1 (l t) h = ![2 * X t / Y t,1,2 / Y t])
    (L : PeriodPair) (evenX : ∀ z ∉ L.lattice, X (-z) = X z)
    (oddY : ∀ z ∉ L.lattice, Y (-z) = -Y z)
    (mem : ∀ z ∉ L.lattice, (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
    (a₄ a₆ : K) {V : A.variety.left.Opens} (hV : V ≤ O) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    let p := fun z => -2 * X z / Y z
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), p (-z) = -p z) ∧
    (∀ᶠ z in 𝓝 (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2) ∧
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ hv,
      ev (vectorOpenPoint A V (l z) hv) ((vectorOpenLE A hV).left.appTop s) = p z := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra (vectorOpen A O)
  intro s w h eV p
  have raw := vectorOpenNear e l d simple h₀ p₀ near a₄ a₆ hV h
  have coeff (k : K) : algebraMap K Γ((O).toScheme,⊤) k =
      @algebraMap K Γ((vectorOpen A O).left,⊤) _ _ (sectionAlgebra (A := vectorOpen A O) ⊤) k := by
    change _ = (vectorOpen A O).hom.appLE ⊤ ⊤ (by simp) ((Scheme.ΓSpecIso (.of K)).inv k)
    erw [Scheme.Hom.appLE_eq_app (vectorOpen A O).hom (U := ⊤)]
    rfl
  obtain ⟨hn,hp⟩ := raw (by
    rw [vectorOpenRatioEq,vectorOpenRatioEq]
    unfold h
    rw [coeff a₄,coeff a₆]
    rfl) eV
  have off : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ L.lattice := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      eventually_mem_nhdsWithin] with z hz nz
    exact fun hm => hz ⟨hm,nz⟩
  refine ⟨?_,hn,off.mono mem,?_⟩
  · filter_upwards [off] with z hz
    unfold p
    rw [evenX z hz,oddY z hz,div_neg]
  · rw [vectorOpenRatioEq] at hp
    exact hp

#print axioms vectorPlaneNear
end Q484.HeightFull
