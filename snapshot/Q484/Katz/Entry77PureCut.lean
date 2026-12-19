import Q484.JointCrystal.Receiving
namespace Q484.Katz
open Q484.JointCrystal Q484.Crystal Q484.Readout Q484.Criterion Filter Topology MvPolynomial
variable {I J K : Type} [NormedField K] [CharZero K]
set_option maxHeartbeats 1500000

noncomputable def entry77PureCut (I J : Type) (B C : Matrix (Fin 2) (Fin 2) K) :
    Col I J → K
  | .moving i j => (C * B) i j
  | s => Q484.JointCrystal.jetDirection I J K s

theorem entry77PureCut_error [Fintype (Col I J)] [DecidableEq (Col I J)]
    {N : ℕ} (p : MvPolynomial (MarkIndex I J ⊕ (Fin 2 × Fin 2)) ℚ)
    (mp : MarkIndex I J → K) (B : Matrix (Fin 2) (Fin 2) K)
    (c d : Cross I J K) (a : Node I J N) (hb : B.det = 1)
    (hp : aeval (markedEntries mp B) p = 0)
    (C : ℕ → Matrix (Fin 2) (Fin 2) K)
    (cut : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∀ i j, ‖B⁻¹ i j - C n i j‖ ≤ δ)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ w, ‖receivingJet p mp B c d a w -
      pureCoordinates (2 * degreeBound p) (entry77PureCut I J B (C n)) w‖ ≤ ε := by
  rw [receiving_at_zero p mp B c d a hb hp]
  have ht (i j : Fin 2) : Tendsto (fun n => C n i j) atTop (𝓝 (B⁻¹ i j)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [cut (δ/2) (half_pos hδ)] with n hn
    rw [dist_comm,dist_eq_norm]
    exact lt_of_le_of_lt (hn i j) (half_lt_self hδ)
  have hm (i j : Fin 2) :
      Tendsto (fun n => (C n * B) i j) atTop (𝓝 ((1 : Matrix (Fin 2) (Fin 2) K) i j)) := by
    have inv := Matrix.nonsing_inv_mul B (show IsUnit B.det by rw [hb]; exact isUnit_one)
    rw [← inv]
    simp only [Matrix.mul_apply,Fin.sum_univ_two]
    exact ((ht i 0).mul_const _).add ((ht i 1).mul_const _)
  have hd (s : Col I J) : Tendsto (fun n => entry77PureCut I J B (C n) s) atTop
      (𝓝 (Q484.JointCrystal.jetDirection I J K s)) := by
    cases s <;> first | exact tendsto_const_nhds | exact hm _ _
  rw [Filter.eventually_all]
  intro w
  have hw : Tendsto (fun n => pureCoordinates (2 * degreeBound p) (entry77PureCut I J B (C n)) w)
      atTop (𝓝 (pureCoordinates (2 * degreeBound p) (Q484.JointCrystal.jetDirection I J K) w)) := by
    unfold pureCoordinates
    generalize (Finset.univ : Finset (Fin (2 * degreeBound p))) = s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact (hd (w i)).mul ih
  filter_upwards [Metric.tendsto_nhds.mp hw ε he] with n hn
  rw [dist_comm,dist_eq_norm] at hn
  exact hn.le

#print axioms entry77PureCut_error
end Q484.Katz
