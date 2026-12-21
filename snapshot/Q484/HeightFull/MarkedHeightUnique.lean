import Q484.HeightFull.AbscissaLift
import Q484.HeightFull.MarkedUnitMapPoint

namespace Q484.HeightFull
open Q484.Height Q484.AddChange
open scoped Classical

theorem markedHeightUnique {G : Type} [AddCommGroup G] (H H' : G → ℝ)
    (s : ∀ (n : ℕ) P, H (n • P) = (n : ℝ)^2 * H P)
    (t : ∀ (n : ℕ) P, H' (n • P) = (n : ℝ)^2 * H' P)
    (h : G → ℝ) (C : ℝ) (d : ∀ P, |h P - 2*H P| ≤ C)
    (e : ∀ P, |h P - 2*H' P| ≤ C) (P : G) : H P = H' P := by
  have le (A B : G → ℝ) (u : ∀ (n : ℕ) x, A (n • x) = (n : ℝ)^2 * A x)
      (v : ∀ (n : ℕ) x, B (n • x) = (n : ℝ)^2 * B x)
      (a : ∀ x, |h x - 2*A x| ≤ C) (b : ∀ x, |h x - 2*B x| ≤ C) : A P ≤ B P := by
    apply sub_nonneg.mp
    refine abscissaNonneg (fun x => B x - A x) ?_ (B := -C) ?_ P
    · intro n x
      rw [u,v,mul_sub]
    · intro x
      linarith only [(abs_le.mp (a x)).1, (abs_le.mp (b x)).2]
  exact le_antisymm (le H H' s t d e) (le H' H t s e d)

#print axioms markedHeightUnique
end Q484.HeightFull
