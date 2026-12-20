import Q484.Main.ThreeFourN7Paper
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj NumberField Classical
namespace Q484.Main
open Q484.Readout Q484.Scales Topology
open Q484.Geometry Q484.Arch Q484.Spread Q484.Smooth Q484.TangentBase
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange NumberField Q484.Local MvPolynomial Matrix Q484.PositiveSection
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false

attribute [local instance] VectorExtension.ambientTopology
set_option maxRecDepth 4096

theorem threeFourRows23 {K L : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {ρ : Type} [Fintype ρ] {x₀ : fieldSource K ⟶ E.total}
    (C : RegularChart E.total x₀ ρ) (params : E.parameters (Fin n)) (good : chartGood params)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {l : ℕ} (i : Fin l) (e : Option (Fin n) → Fin n ↪ Fin l)
    {S : Finset (Fin l → ℕ)} {Y : Type} (idx : Y ≃ FullGrid (Fin n) N × ↥S)
    (M bitsMax D₀ d : ℕ) (Q₀ : ℝ) (im : K)
    {F : Type} (r₀ : F → ℝ)
    (physical : (F → Matrix Y Y L) → Prop)
    (rankBound : Matrix Y Y L → Prop)
    (rates corrected original : (F → Matrix Y Y L) → Matrix Y Y L → Prop)
    (built : ∃ raw : F → Matrix Y Y L,
      (∀ w, polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im (r₀ w) (raw w)) ∧
      physical raw ∧ ∃ U, rankBound U ∧ rates raw U ∧ corrected raw U)
    (rows : ∀ raw : F → Matrix Y Y L,
      (∀ w, polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im (r₀ w) (raw w)) →
      ∀ U, rankBound U → rates raw U → original raw U) :
    ∃ raw : F → Matrix Y Y L,
      (∀ w, polynomialRowBits C params good Q label i e idx M bitsMax D₀ d Q₀ im (r₀ w) (raw w)) ∧
      physical raw ∧ ∃ U, rankBound U ∧ rates raw U ∧ corrected raw U ∧ original raw U := by
  obtain ⟨raw, bits, approx, U, rankU, localRates, correction⟩ := built
  exact ⟨raw, bits, approx, U, rankU, localRates, correction, rows raw bits U rankU localRates⟩

#print axioms threeFourRows23
end Q484.Main
