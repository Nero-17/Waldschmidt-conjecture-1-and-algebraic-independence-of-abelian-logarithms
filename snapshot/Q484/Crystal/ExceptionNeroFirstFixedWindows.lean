import Q484.Crystal.ExceptionNeroFirstCMRead
import Q484.Crystal.ExceptionNeroFirstCMGeometry
import Q484.Crystal.ExceptionNeroFirstOverKernel
import Q484.Crystal.ExceptionNeroFirstModeUnit
namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots
open Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression

open Q484.MixedSlots Q484.Main Q484.Readout Q484.OneEquation Q484.Scales Filter MvPolynomial
open scoped Classical NumberField
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ


def firstFixedWindows {F K : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] {m : ℕ} (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (δ : ℂ) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K) : Prop :=
  ∀ (k : ℕ), 2 ≤ k+1 →
    ∀ (J : Type) [Fintype J] [DecidableEq J] (word : J → Fin (k+1) → Fin m × Fin 4),
      let w := doubleWord word
      let first : Fin (k+1) := 0
      let e := Fintype.equivFin (Coord (Fin m) (Bool × J))
      (∃ d : Fin m → ℕ, (∀ i, 0 < d i) ∧ ∀ j i, Fintype.card {t // (w j t).1 = i} = 4*d i) →
      ∀ (E : IntermediateField F ℂ) [NumberField E] (τ : E →+* K),
      (∀ z, τ (algebraMap F E z) = σ z) → (∃ i : E, i^2 = -1) →
      ∀ (u : (Bool × J) × (Fin (k+1) → Fin 2) → E) (Γ : Label (Fin m) (Bool × J) × Fin 5 → K),
      (∀ l, fiveShears (fun i => Γ (l,i)) = V (original w first l)) →
      firstWindow w first e B (fun l => (A l).map (algebraMap F E)) u
        (fun l => δ • (Ω' l)⁻¹) δ (fun _ => δ • Ω₀⁻¹) τ Γ

theorem firstFixedToActual {L F K : Type} [Field L] [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [Algebra L K] {m : ℕ} (w₀ : L)
    (δ : ℂ) (Ω' : Fin m × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (σ : F →+* K) (s : Fin m → K) (X : Fin m → NeroSL K)
    (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (ha : ∀ l, (A l).det = 1)
    (act : ∀ l, V l * (A l).map σ =
      !![s l.1,0;0,(s l.1)⁻¹] *
        ((neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
          (neroConcreteNormalize (neroConcreteQ w₀)) l.2).map (algebraMap L K) * (X l.1).val))
    (fixed : firstFixedWindows V δ Ω' Ω₀ A B σ) :
    firstActualWindows w₀ δ Ω' Ω₀ A B σ s X := by
  unfold firstActualWindows
  dsimp only
  intro k hk J _ _ word count E _ τ extτ root u Γ hΓ
  refine fixed k hk J word count E τ extτ root u Γ ?_
  intro l
  let r := original (doubleWord word) (0 : Fin (k+1)) l
  have inv : IsUnit ((A r).map σ).det := by
    rw [show ((A r).map σ).det = σ (A r).det from (σ.map_det _).symm, ha, map_one]
    exact isUnit_one
  have eq := congrArg (fun T => T * ((A r).map σ)⁻¹) ((hΓ l).trans (act r).symm)
  change fiveShears (fun i => Γ (l,i)) * (A r).map σ * ((A r).map σ)⁻¹ = V r * (A r).map σ * ((A r).map σ)⁻¹ at eq
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ inv, Matrix.mul_one] using eq

#print axioms firstFixedToActual
end Q484.Crystal.NeroFirstCopy
