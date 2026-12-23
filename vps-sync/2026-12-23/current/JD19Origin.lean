import JC19Pivot
import Q484.Local.HyperplaneChart
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem originPivotD19 {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
    {I : Type} (f : A.variety.left ⟶ space I K)
    (D : ℕ)
    (intersection : ∀ j : I, (∃ P : A.pointsOver F,
        (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K j) →
      ∃ T : Finset (A.pointsOver F), T.card ≤ D ∧
        ∀ P : A.pointsOver F, N • P = 0 →
          (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K j → P ∈ T) :
    ∃ i : I, ((projectAmbient E F (label 0)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K i ∧
    (univ.filter fun u : Fin n → ZMod N =>
      ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i).card ≤ D := by
  let Z := (projectAmbient E F (label 0)).toMul.left ≫ f
  have hh : (⊥ : PrimeSpectrum F) ∈ ⨆ j : I, Z ⁻¹ᵁ U K j := by
    rw [hyperplane_cover]
    trivial
  obtain ⟨i,hi₀⟩ := TopologicalSpace.Opens.mem_iSup.mp hh
  exact ⟨i,hi₀,projectedPivotCardC19 E label hi f i hi₀ D intersection⟩
end Q484.Main
