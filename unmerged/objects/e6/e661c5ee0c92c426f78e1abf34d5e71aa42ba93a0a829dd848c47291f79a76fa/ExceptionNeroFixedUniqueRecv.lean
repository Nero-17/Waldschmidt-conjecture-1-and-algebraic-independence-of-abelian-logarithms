import Q484.MixedSlots.ThreeGridDReadN7
import Q484.MixedSlots.ThreeGridFixedDataN6
namespace Q484.Crystal.NeroFirstCopy
open Q484.CompareFull
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2100000
open Q484.PositiveSection
open Q484.OneEquation
open scoped Matrix
set_option linter.unusedVariables false
open Q484.Division Q484.Local
open Q484.Mixed
open Q484.ChartPhysical Q484.FourierCut Q484.Arch
open MvPolynomial
open Q484.Height Q484.JointCrystal Q484.Crystal WeierstrassCurve.Affine
open Q484.MixedSlots Q484.Main Q484.NodeVary
theorem fixedUniqueRecv {I J F E : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Field F] [NumberField F] [Algebra F ℂ]
    (L : IntermediateField F ℂ) [NumberField L] [Field E] {k₀ d : ℕ}
    (w : J → Fin (k₀+1) → I × Fin 4) (first : Fin (k₀+1)) (e : Coord I J ≃ Fin d)
    (A₀ : I × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (weight : J × (Fin (k₀+1) → Fin 2) → L)
    (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ)
    (M D : ℕ → ℕ) (e₁ : ℕ) (E₀ K₀ C₀ accuracy : ℝ)
    (tensor : (Fin (k₀+1) → Fin d) → MvPolynomial (Label I J × Fin 5) L)
    (b₀ cGrid u T A C : ℝ)
    (ι : L →+* E) (Γ : Label I J × Fin 5 → E)
    (v₀ : Ideal (𝓞 L)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(3 : ℤ)})]
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
    (h : (Fin (k₀+1) → Fin d) → ℂ) (t : ℝ) :
    let δ := 2 * Real.pi * Complex.I
    let k := k₀+1
    let origin := firstA w first (fun l => (A₀ l).map (algebraMap F L)) e weight
    let matrix := receivePolynomial e (receiveShears L)
    let tangent := receiveMatrix e δ (fun l => δ • (Ω₀ l)⁻¹)
    let valid := fun r (S : AddSubgroup ((Fin k → Fin d) → ZMod (M r^k))) =>
      S.index = M r ∧
      (∀ [NeZero (M r^k)] [Fintype S], sampledBounds h (M r) k (M r^k) S) ∧
      GridTest k matrix (algebraMap L ℂ) tangent tensor (M r) (D r) 3 t S
    (∃ᶠ r in atTop, ¬ 3 ∣ M r ∧ ∃ S, valid r S) →
    (∀ᶠ r in atTop, ¬ 3 ∣ M r → ∀ S, valid r S →
      ThreeGridDConsumerN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C r S ι Γ v₀ →
      ¬ NodeGrid L M D k d 3 e₁ E₀ K₀ C₀ accuracy (Label I J × Fin 5) origin tensor b₀ cGrid k u T A C r matrix tangent S ι Γ v₀) →
    ∃ᶠ r in atTop, ¬ 3 ∣ M r ∧ ∃ S : AddSubgroup ((Fin k → Fin d) → ZMod (M r^k)),
      S.index = M r ∧
      (∀ [NeZero (M r^k)] [Fintype S], sampledBounds h (M r) k (M r^k) S) ∧
      GridTest k matrix (algebraMap L ℂ) tangent tensor (M r) (D r) 3 t S ∧
      ¬ NodeGrid L M D k d 3 e₁ E₀ K₀ C₀ accuracy (Label I J × Fin 5) origin tensor b₀ cGrid k u T A C r matrix tangent S ι Γ v₀ := by
  intro δ k origin matrix tangent valid freq ev
  refine (freq.and_eventually ev).mono ?_
  rintro r ⟨⟨hp,S,hS⟩,step⟩
  exact ⟨hp,S,hS.1,hS.2.1,hS.2.2,step hp S hS
    (threeGridDConsumerN7 L w first e A₀ weight Ω₀ M D e₁ E₀ K₀ C₀ accuracy tensor b₀ cGrid u T A C r S ι Γ v₀ hΩ)⟩

#print axioms fixedUniqueRecv
end Q484.Crystal.NeroFirstCopy

