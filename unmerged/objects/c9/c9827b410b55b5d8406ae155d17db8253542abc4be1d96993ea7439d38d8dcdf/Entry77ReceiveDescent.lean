import Q484.Katz.Entry77CutJet
namespace Q484.Katz
open Filter Topology Matrix
theorem entry77ReceiveDescent {D K : Type} [NormedField D] [CompleteSpace D] [NormedField K]
    (lift : D →+* K) (iso : ∀ x, ‖lift x‖ = ‖x‖)
    (B : Matrix (Fin 2) (Fin 2) K) (hb : B.det = 1)
    (C : ℕ → Matrix (Fin 2) (Fin 2) K)
    (hC : ∀ n i j, ∃ x, lift x = C n i j)
    (cut : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i j, ‖B⁻¹ i j - C n i j‖ ≤ δ) :
    ∃ T : Matrix (Fin 2) (Fin 2) D, T.map lift = B := by
  have hiso : Isometry lift := by
    refine Isometry.of_dist_eq fun a b => ?_
    rw [dist_eq_norm,dist_eq_norm,← map_sub,iso]
  have hin (i j : Fin 2) : ∃ x, lift x = B⁻¹ i j := by
    have ht : Tendsto (fun n => C n i j) atTop (𝓝 (B⁻¹ i j)) := by
      apply Metric.tendsto_nhds.mpr
      intro δ hδ
      filter_upwards [cut (δ/2) (half_pos hδ)] with n hn
      rw [dist_comm,dist_eq_norm]
      exact lt_of_le_of_lt (hn i j) (half_lt_self hδ)
    exact hiso.isClosedEmbedding.isClosed_range.mem_of_tendsto ht (Eventually.of_forall fun n => hC n i j)
  choose A ha using hin
  let U := Matrix.of A
  have hU : U.map lift = B⁻¹ := by ext i j; exact ha i j
  refine ⟨U.adjugate,?_⟩
  refine (lift.map_adjugate U).trans ?_
  change (U.map lift).adjugate = B
  rw [hU, Matrix.inv_def, hb]
  simp only [Ring.inverse_one, one_smul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
#print axioms entry77ReceiveDescent
end Q484.Katz
