import Q484.Crystal.ExceptionNeroFirstGamma
import Q484.MixedSlots.ThreeGridReceiveShearsN6

namespace Q484.Crystal.NeroFirstCopy
open Finset Q484.Tensor MvPolynomial
open scoped Classical

theorem firstFiniteBlocks {I K : Type} [Field K]
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (s : I → K) (hs : ∀ i, s i ≠ 0)
    (g : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (X : I → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ l, (A l).det ≠ 0)
    (he : ∀ l : I × Fin 4, (g l.2 * X l.1).det = (A l).det) :
    ∃ z : I × Fin 4 → Fin 5 → K, ∀ l, fiveShears (z l) * A l =
      !![s l.1,0;0,(s l.1)⁻¹] * (g l.2 * X l.1) := by
  classical
  have p (l : I × Fin 4) : ∃ z : Fin 5 → K, fiveShears z * A l =
      !![s l.1,0;0,(s l.1)⁻¹] * (g l.2 * X l.1) := by
    let D : Matrix (Fin 2) (Fin 2) K := !![s l.1,0;0,(s l.1)⁻¹]
    have hD : D.det = 1 := by simp [D, Matrix.det_fin_two, hs]
    have det : (D * (g l.2 * X l.1) * (A l)⁻¹).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul D, hD, he l, Matrix.det_nonsing_inv,
        one_mul, Ring.inverse_eq_inv, mul_inv_cancel₀ (hA l)]
    obtain ⟨z,hz⟩ := fiveShears_surj _ det
    refine ⟨z, ?_⟩
    rw [hz, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hA l)),
      Matrix.mul_one]
  exact Classical.axiomOfChoice p

theorem firstFinite {I J K E : Type} [Field K] [Field E] [Fintype I] [DecidableEq I]
    [Fintype J] {k d : ℕ} (w : J → Fin k → I × Fin 4) (first : Fin k)
    (A : I × Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (e : Coord I J ≃ Fin d) (τ : E →+* K)
    (Φ : J → (Fin k → Fin 2) → K)
    (s : I → K) (hs : ∀ i, s i ≠ 0)
    (g : Fin 4 → Matrix (Fin 2) (Fin 2) K)
    (X : I → Matrix (Fin 2) (Fin 2) K)
    (hA : ∀ l, (A l).det ≠ 0)
    (he : ∀ l : I × Fin 4, (g l.2 * X l.1).det = (A l).det)
    (bal : ∀ j a, Φ j a ≠ 0 → ∀ i,
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 0).card =
      ((univ.filter fun t => (w j t).1 = i).filter fun t => a t = 1).card)
    (x : J × (Fin k → Fin 2) → K) :
    ∃ Γ : Label I J × Fin 5 → K,
      (∀ l, fiveShears (fun i => Γ (l,i)) * A (original w first l) =
        !![s (original w first l).1,0;0,(s (original w first l).1)⁻¹] *
          (g (original w first l).2 * X (original w first l).1)) ∧
      readWords w first e Φ ((tensorMatrix k
        ((receivePolynomial e (receiveShears E)).map (eval₂Hom τ Γ))).mulVec
        (firstA w first A e x)) =
      ∑ j, ∑ a, Φ j a * (localTensor w (fun l => g l.2 * X l.1) j).mulVec
        (fun b => x (j,b)) a := by
  obtain ⟨z,hz⟩ := firstFiniteBlocks A s hs g X hA he
  refine ⟨fun p => z (original w first p.1) p.2, fun l => hz (original w first l), ?_⟩
  rw [receiveShears_map]
  exact firstGamma w first A e 1 _ Φ s hs g X (fun l => hz (original w first l)) bal x

#print axioms firstFinite
end Q484.Crystal.NeroFirstCopy
