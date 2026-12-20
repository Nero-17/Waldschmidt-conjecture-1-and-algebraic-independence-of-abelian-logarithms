import Q484.Crystal.LocalShearLift23
import Q484.MixedSlots.ThreeGridFixedDataN6

namespace Q484.Crystal.NeroFirstCopy
open Q484.MixedSlots Q484.OneEquation Q484.NodeVary Q484.General Q484.Upper
open Q484.Readout Q484.MovingCompare Q484.Scales Q484.Stopping Q484.Main Q484.Criterion
open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid
open Q484.Smooth Q484.Corners Q484.Compression
open scoped Classical

theorem localWindow23 {F E K : Type} [Field F] [Field E] [NormedField K]
    {m k : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (f : F →+* E) (σ : F →+* K) (τ : E →+* K) (h : σ = τ.comp f)
    (V : Fin m × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (word : J → Fin (k+1) → Fin m × Fin 4)
    (det : ∀ a, (V a).det = 1)
    (small : ∀ a r c, V a r c ∈ fixedUniqueClosure σ) :
    let w := doubleWord word
    let first : Fin (k+1) := 0
    ∃ Γ₀ : Label (Fin m) (Bool × J) × Fin 5 → fixedUniqueClosure τ,
      (fixedUniqueClosure τ).subtype.comp (fixedUniqueClosureMap τ) = τ ∧
      (∀ l, fiveShears (fun i => (fixedUniqueClosure τ).subtype (Γ₀ (l,i))) =
        V (original w first l)) ∧
      ∀ l l', V (original w first l) = V (original w first l') →
        ∀ i, Γ₀ (l,i) = Γ₀ (l',i) := by
  intro w first
  obtain ⟨Γ₀, hs, he⟩ := localShearLift23 f σ τ h V
    (fun l : Label (Fin m) (Bool × J) => original w first l) det small
  exact ⟨Γ₀, fixedUniqueClosureMap_comp τ, hs, he⟩

#print axioms localWindow23
end Q484.Crystal.NeroFirstCopy
