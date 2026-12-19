import Q484.Crystal.ExceptionNeroFirstFinite
import Q484.Crystal.ExceptionNeroFirstComplex
import Q484.Crystal.ExceptionNeroFirstArrow

namespace Q484.Crystal.NeroFirstCopy
open Finset Q484.Tensor MvPolynomial
open scoped Classical

theorem firstFiniteEval {I J K E : Type} [Field K] [Field E] [Fintype I] [DecidableEq I]
    [Fintype J] {k d : ℕ} (w : J → Fin k → I × Fin 4) (first : Fin k)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) E)
    (e : Coord I J ≃ Fin d) (τ : E →+* K)
    (Φ : J → (Fin k → Fin 2) → E)
    (s : I → K) (hs : ∀ i, s i ≠ 0)
    (g : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (X : I → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ l, (A l).det ≠ 0)
    (he : ∀ l : I × Fin 4, (g l.2 * X l.1).det = τ (A l).det)
    (bal : ∀ j a, Φ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (x : J × (Fin k → Fin 2) → E) :
    ∃ Γ : Label I J × Fin 5 → K,
      (∀ l, fiveShears (fun i => Γ (l,i)) * (A (original w first l)).map τ =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          (g (original w first l).2 * X (original w first l).1)) ∧
      eval₂Hom τ Γ (firstComplexPoly w first e (receivePolynomial e (receiveShears E))
        (firstA w first A e x) Φ) =
      ∑ j, ∑ a, τ (Φ j a) * (localTensor w (fun l => g l.2 * X l.1) j).mulVec
        (fun b => τ (x (j,b))) a := by
  have hm (l) : ((A l).map τ).det = τ (A l).det := by
    simp [Matrix.det_fin_two]
  obtain ⟨Γ,hΓ,h⟩ := firstFinite w first (fun l => (A l).map τ) e τ
    (fun j a => τ (Φ j a)) s hs g X
    (fun l => by rw [hm]; exact fun hz => hA l (τ.injective (hz.trans (map_zero τ).symm)))
    (fun l => (he l).trans (hm l).symm)
    (fun j a hn => bal j a (fun hz => hn (by rw [hz, map_zero]))) (τ ∘ x)
  refine ⟨Γ,hΓ,?_⟩
  have hx : τ ∘ (firstA w first A e x) =
      firstA w first (fun l => (A l).map τ) e (τ ∘ x) := by
    funext i
    simp [firstA, rightInput, LinearMap.sum_apply, Finset.sum_apply, insertWord,
      Matrix.mulVec, dotProduct, localTensor, apply_ite τ]
  rw [firstComplexEval,hx]
  exact h

#print axioms firstFiniteEval
end Q484.Crystal.NeroFirstCopy
