import Q484.Crystal.ExceptionNeroFiveCoeff
import Q484.Crystal.ExceptionNeroBinaryPower
namespace Q484.Crystal
variable {K : Type} [Field K]

theorem exceptionNeroFiveDiag (r s : (Fin 4 → Fin 2) → K) (C : (Fin 2 → K) → K)
    (hr : ∀ u : Fin 2 → K, (∑ q : Fin 4 → Fin 2, r q * ∏ i, u (q i)) = C u * u 0)
    (hs : ∀ u : Fin 2 → K, (∑ q : Fin 4 → Fin 2, s q * ∏ i, u (q i)) = C u * u 1)
    (z : K) :
    (∑ p : Option (Fin 4) → Fin 2, z^neroBinaryWeight p * neroFiveCoeff r s p) = 0 := by
  let u : Fin 2 → K := fun i => if i = 1 then z else 1
  have hp (p : Option (Fin 4) → Fin 2) : (∏ i, u (p i)) = z^neroBinaryWeight p := by
    unfold u neroBinaryWeight
    rw [← Finset.prod_filter,Finset.prod_const]
  calc
    _ = ∑ p : Option (Fin 4) → Fin 2, neroFiveCoeff r s p * ∏ i, u (p i) := by
      exact Finset.sum_congr rfl fun p _ => by rw [hp,mul_comm]
    _ = u 0 * (C u * u 1) - u 1 * (C u * u 0) := by
      simpa only [hs u,hr u] using exceptionNeroFiveCoeff r s (fun _ => u)
    _ = 0 := by ring

#print axioms exceptionNeroFiveDiag
end Q484.Crystal
