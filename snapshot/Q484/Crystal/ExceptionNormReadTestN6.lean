import Q484.Crystal.ExceptionNeroGateFinalEven

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
open Finset
variable {K L : Type} [Field L] [Field K] [Algebra L K] {s : ℕ}

def normReadN6 (bar : L ≃+* L) (w₀ : L) (x : Fin s → NeroSL K) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∀ (J : Type) [Fintype J] [DecidableEq J] (word : J → Fin n → Fin s × Fin 4)
      (Φ : J → (Fin n → Fin 2) → L),
      let w := doubleWord word
      let Ψ := doubleRow w₀ Φ (fun j => neroFlatMate bar (Φ j))
      let B := neroModeMatrix (neroConcreteNormalize (neroConcreteP w₀))
        (neroConcreteNormalize (neroConcreteQ w₀))
      (∃ d : Fin s → ℕ, (∀ i, 0 < d i) ∧ ∀ j i, Fintype.card {t // (w j t).1 = i} = 4*d i) →
      (∀ j u, Ψ j u ≠ 0 → ∀ i,
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 0).card =
        ((univ.filter fun t => (w j t).1 = i).filter fun t => u t = 1).card) →
      ∀ (D : Type) [Fintype D] (V : D → (Bool × J) × (Fin n → Fin 2) → L),
        (∃ Y r, gateRead w Ψ B (V r) Y ≠ 0) →
        (∀ W : Submodule L ((Bool × J) × (Fin n → Fin 2) → L), (∀ j, V j ∈ W) →
          (∀ g : Fin s → NeroSL L, ∀ y, y ∈ W → firstAct w (fun i => (g i).val) y ∈ W) →
          ∀ i, Pi.single i 1 ∈ W) →
        ∃ r, (∑ j, ∑ a, algebraMap L K (Ψ j a) * (localTensor w
          (fun l => (B l.2).map (algebraMap L K) * (x l.1).val) j).mulVec
          (fun b => algebraMap L K (V r (j,b))) a) ≠ 0

end Q484.Crystal.NeroFirstCopy
