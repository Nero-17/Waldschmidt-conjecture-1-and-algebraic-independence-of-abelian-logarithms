import Q484.Crystal.ExceptionNeroFirstRead
import Q484.Crystal.ExceptionNeroWeightValue

namespace Q484.Crystal.NeroFirstCopy
open Finset Q484.Tensor
open scoped Classical

theorem firstGamma {I J K : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J]
    {k d : ℕ} (w : J → Fin k → I × Fin 4) (first : Fin k)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (e : Coord I J ≃ Fin d) (c : K)
    (Γ : Label I J → Matrix (Fin 2) (Fin 2) K)
    (Φ : J → (Fin k → Fin 2) → K)
    (s : I → K) (hs : ∀ i, s i ≠ 0)
    (g : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (X : I → Matrix (Fin 2) (Fin 2) K)
    (hΓ : ∀ l, Γ l * A (original w first l) =
      !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
        (g (original w first l).2 * X (original w first l).1))
    (bal : ∀ j a, Φ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (x : J × (Fin k → Fin 2) → K) :
    readWords w first e Φ ((tensorMatrix k (receiveMatrix e c Γ)).mulVec
      (firstA w first A e x)) =
    ∑ j, ∑ a, Φ j a * (localTensor w (fun l => g l.2 * X l.1) j).mulVec
      (fun b => x (j,b)) a := by
  rw [firstRead]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : Φ j a = 0
  · simp only [ha, zero_mul]
  rw [Matrix.mulVec_mulVec]
  apply congrArg (fun z => Φ j a * z)
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun b _ => congrArg (fun z => z * x (j,b)) ?_
  have h (t : Fin k) : Γ (copy w first j t) * A (w j t) =
      !![s (w j t).1,0;0,(s (w j t).1)⁻¹] * (g (w j t).2 * X (w j t).1) := by
    simpa only [pullback] using hΓ (copy w first j t)
  have prod : (wordTensor w first Γ j * localTensor w A j) a b =
      ∏ t, (Γ (copy w first j t) * A (w j t)) (a t) (b t) := by
    simp only [Matrix.mul_apply,wordTensor,localTensor,Matrix.of_apply]
    rw [Fintype.prod_sum (fun t r => Γ (copy w first j t) (a t) r * A (w j t) r (b t))]
    simp only [Finset.prod_mul_distrib]
  rw [prod]
  simp_rw [h]
  exact exceptionNeroWeightValue (fun t => (w j t).1) a b s hs
    (fun t => g (w j t).2 * X (w j t).1) (bal j a ha)

#print axioms firstGamma
end Q484.Crystal.NeroFirstCopy
