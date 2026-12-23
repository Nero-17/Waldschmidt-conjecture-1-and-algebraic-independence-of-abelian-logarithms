import ShiftU5Couplings
import Q484.Smooth.Bits

namespace Q484.Sampling
open Q484.Smooth
noncomputable section

def u5ReadTest (N s m H n : ℕ) (δ : ℝ) (e : Fin (m*s) ≃ Fin m × Fin s)
    (d : Fin H × (Fin m → Fin (N / 2^s))) (y : Fin (m*s) → Bool)
    (i : Fin (m*s)) (b : Bool) : ℝ :=
  correctedHalf centeredLength (cosineDensity n) δ b
    (retainedPhase (N := N) (s := s)
      ((retainedBitEquiv s).symm (fun j => y (e.symm ((e i).1,j))), d.2 (e i).1) (e i).2)

theorem u5ReadError (N s m H n : ℕ) (δ : ℝ) (hn : 1 ≤ n) (hδ : 0 ≤ δ)
    (e : Fin (m*s) ≃ Fin m × Fin s) :
    (∑ d : Fin H × (Fin m → Fin (N / 2^s)), ∑ y : Fin (m*s) → Bool,
      ∑ x : Fin (m*s) → Bool,
      |(∏ i, u5ReadTest N s m H n δ e d y i (x i)) - (if x = y then 1 else 0)|) ≤
    2 ^ (m*s + 1) * ((H * (N / 2^s)^m : ℕ) : ℝ) * (m*s : ℕ) *
      (8 * Real.sqrt n * Real.exp (-(4 * δ ^ 2) * n)) := by
  rw [← show Fintype.card (Fin H × (Fin m → Fin (N / 2^s))) = H * (N / 2^s)^m by
    simp [Fintype.card_fun]]
  apply smoothArrayMass (u5ReadTest N s m H n δ e)
  · intro d y i b
    exact ((corrected_cosine_bounds hn hδ _).2 b).1
  · intro d y i
    exact (corrected_cosine_bounds hn hδ _).1
  · intro d y i
    let w : Fin s → Bool := fun j => y (e.symm ((e i).1,j))
    let a : Fin (2^s) × Fin (N / 2^s) := ((retainedBitEquiv s).symm w, d.2 (e i).1)
    have ha : retainedBit a.1 = w := (retainedBitEquiv s).apply_symm_apply w
    have hi := retainedIndicator (N := N) (s := s) a (e i).2
    rw [ha, show w (e i).2 = y i by simp [w]] at hi
    have hb := ((corrected_cosine_bounds hn hδ (retainedPhase (N := N) a (e i).2)).2 (y i)).2
    rw [hi, abs_sub_comm] at hb
    exact (le_abs_self _).trans hb

end
end Q484.Sampling
