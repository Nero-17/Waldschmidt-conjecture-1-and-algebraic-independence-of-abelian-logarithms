import Q484.Smooth.RoundIdeal
import Q484.Smooth.ChainError

namespace Q484.Smooth

open scoped NumberField

variable {K : Type*} [Field K] [NumberField K] {m n : Type*}

theorem entryApprox_of_round {x y : ℂ} {a δ B : ℝ}
    (ha : ‖x‖ ≤ a) (he : ‖x - y‖ ≤ δ) (hB : a + δ ≤ B) :
    entryApprox B δ x y := by
  have hd : 0 ≤ δ := (norm_nonneg _).trans he
  refine ⟨ha.trans ((le_add_of_nonneg_right hd).trans hB), ?_, he⟩
  calc
    ‖y‖ = ‖x - (x - y)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖x‖ + ‖x - y‖ := norm_sub_le _ _
    _ ≤ B := (add_le_add ha he).trans hB

/-- Endpoint and factor matrices use the same ideal whenever the precision agrees. -/
theorem gaussianDyadicEntryRound (σ : K →+* ℂ) (i : K) (hi : σ i = Complex.I)
    (bits : ℕ) (A : Matrix m n ℂ) {a δ B : ℝ}
    (ha : ∀ j k, ‖A j k‖ ≤ a) (hδ : 2 / (2 : ℝ)^bits ≤ δ) (hB : a + δ ≤ B) :
    ∃ L : Matrix m n K, ∀ j k,
      IdealClears (Ideal.span {(↑((2 : ℕ)^bits) : 𝓞 K)}) (L j k) ∧
      entryApprox B δ (σ (L j k)) (A j k) := by
  obtain ⟨w, D, rfl, _, _, hw⟩ := gaussianDyadicRoundIdeal σ i hi bits
    (fun p : m × n => A p.1 p.2)
  refine ⟨Matrix.of (fun j k => w (j, k)), fun j k => ?_⟩
  have h := entryApprox_of_round (ha j k) ((hw (j, k)).2.trans hδ) hB
  refine ⟨(hw (j, k)).1, h.2.1, h.1, ?_⟩
  rw [norm_sub_rev]
  exact h.2.2

end Q484.Smooth

