import Q484.Crystal.ExceptionNeroReadZero

namespace Q484.Crystal.NeroFirstCopy
open scoped Classical

theorem firstWeightedKernel {I J H L E K : Type} [Field L] [Field E] [Field K]
    [Algebra L E] [Algebra L K] [Fintype I] [Fintype J] [Fintype H] {k : ℕ}
    (w : J → Fin k → I × Fin 4) (Φ : J → (Fin k → Fin 2) → L)
    (B : Fin 4 → Matrix (Fin 2) (Fin 2) L) (V : H → J × (Fin k → Fin 2) → L)
    (X : I → NeroSL K)
    (zero : ∀ r, (∑ j, ∑ a, algebraMap L K (Φ j a) * (localTensor w
      (fun l => (B l.2).map (algebraMap L K) * (X l.1).val) j).mulVec
      (fun b => algebraMap L K (V r (j,b))) a) = 0)
    (τ : E →+* K) (compat : ∀ a, τ (algebraMap L E a) = algebraMap L K a)
    (β : H → E) (u : J × (Fin k → Fin 2) → E)
    (hu : ∀ i, u i = ∑ r, algebraMap L E (V r i) * β r)
    (Ψ : J → (Fin k → Fin 2) → E) (hΨ : ∀ j a, Ψ j a = algebraMap L E (Φ j a)) :
    (∑ j, ∑ t, τ (Ψ j t) * (localTensor w
      (fun l => (B l.2).map (algebraMap L K) * (X l.1).val) j).mulVec
      (fun b => τ (u (j,b))) t) = 0 := by
  let T := gateRead w (fun j t => algebraMap L K (Φ j t))
    (fun a => (B a).map (algebraMap L K))
  let v := fun r i => algebraMap L K (V r i)
  have hz (r : H) : T (v r) X = 0 := zero r
  have sum : (fun i => τ (u i)) = ∑ r, τ (β r) • v r := by
    funext i
    rw [hu,map_sum]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,v,map_mul,compat]
    exact Finset.sum_congr rfl fun r _ => mul_comm _ _
  simp only [hΨ,compat]
  change T (fun i => τ (u i)) X = 0
  rw [sum,map_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun r _ => by rw [map_smul,Pi.smul_apply,hz,smul_zero]

#print axioms firstWeightedKernel
end Q484.Crystal.NeroFirstCopy
