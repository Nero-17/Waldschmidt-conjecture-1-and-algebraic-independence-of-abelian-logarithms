import Q484.CMGrid25.JetExclusion
import Q484.CMGrid25.OrbitWindow
import Q484.CMGrid25.StoppedCM

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Main Q484.Crystal Q484.Readout
open Q484.Stopping Q484.Criterion Q484.Scales Filter MvPolynomial
noncomputable section
variable {I J K : Type} [Field K] [CharZero K] [Finite I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem cm_window_preceding {b d : ℕ} (hb : 0 < b) (j : ℕ → ℕ)
    (hj : ∀ᶠ t in atTop, j t < d) :
    let scale := fun t => stageSize d (level b d t) (j t)
    Tendsto scale atTop atTop ∧
      ∀ᶠ t in atTop, ∀ i < j t,
        cutoff b t i ≤ ((2^((scale t)^4) : ℕ) : ℤ) ∧
        stageError d (level b d t) i ≤ ((2:ℝ)^(2*(scale t)^5))⁻¹ := by
  intro scale
  constructor
  · refine tendsto_atTop.2 fun N => ?_
    filter_upwards [(level_top b d).eventually (eventually_ge_atTop N),
      (level_top b d).eventually (eventually_ge_atTop 1)] with t hN ht
    exact hN.trans (stageSize_ge d (level b d t) (j t) ht)
  filter_upwards [hj, eventually_ge_atTop 1,
    (level_top b d).eventually (eventually_ge_atTop 2)] with t h ht hn
  intro i hi
  have hn1 : 1 ≤ level b d t := by omega
  have hge : level b d t ≤ scale t := stageSize_ge d _ _ hn1
  have h1 := hn1.trans hge
  constructor
  · refine (cutoff_le hb ht (hi.trans h).le).trans ?_
    push_cast
    apply pow_le_pow_right₀ (by norm_num)
    exact hge.trans (by simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 4 by decide))
  · unfold stageError
    apply inv_anti₀ (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    have h5 : 2 ≤ (scale t)^5 := hn.trans (hge.trans (by
      simpa using Nat.pow_le_pow_right h1 (show 1 ≤ 5 by decide)))
    calc
      _ ≤ (scale t)^5 * (scale t)^5 := Nat.mul_le_mul_right _ h5
      _ = (scale t)^10 := (pow_add _ 5 5).symm
      _ ≤ _ := Nat.pow_le_pow_left (stageSize_anti d _ hn1 (Nat.succ_le_of_lt hi)) _

set_option maxHeartbeats 2800000 in
theorem cm_window_residual (row col : J → I) (e n : ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (x : MarkParam I J → K)
    (hx : aeval (projectMarks x) f = 0) (a : MarkIndex I J → ℤ)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (r : ℕ) (Φ : MarkPower I J r →L[ℂ] ℂ) (b d D : ℕ) (hb : 0 < b)
    (j : ℕ → ℕ) :
    let w := markNormalized row col e n U v z 0 0
    let W := fun t => markedStage r w (cutoff b t) (stageError d (level b d t)) (j t)
    let scale := fun t => stageSize d (level b d t) (j t)
    (∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t)) →
    (∀ᶠ t in atTop, ∀ u c, ∀ y ∈ W t, tensorAction (2*r) (markMatrix row col e n u c) y ∈ W t) →
    (∀ᶠ t in atTop, ∃ m, scale t ≤ m ∧ m ≤ 2*scale t ∧ ∃ L, L ≤ m^D ∧
      (W t ⊓ LinearMap.ker Φ.toLinearMap < W t →
        ∀ y : (MarkParam I J → Fin L) → MarkPower I J r,
        (∀ i, y i ∈ W t) → (∀ i, Φ (y i) = 0) →
        (∀ i, ‖gridTensor row col r U f a (some i) - y i‖ ≤ (((2:ℝ)^(m^4))⁻¹)) → False)) →
    ∀ M : ℕ, ∃ l ≥ M, Nonempty
      (MarkedResidual row col e n U v z f (aeval (projectMarks x) f) a r Φ (D+1) l) := by
  intro w W scale stop stable exclude
  obtain ⟨growth,prev⟩ := cm_window_preceding hb j (d := d) (stop.mono fun _ h => h.1)
  refine residual_of_gridTensor row col r U f a e n v z Φ ha D (cutoff b)
    (fun t => stageError d (level b d t)) j scale growth prev stable ?_
  filter_upwards [exclude] with t h
  obtain ⟨m,lo,hi,L,hL,hex⟩ := h
  exact ⟨m,lo,hi,L,hL,cm_trace_of_jet_exclusion row col r U f a ha hx (W t) Φ L _ hex⟩

end
end Q484.Signed
