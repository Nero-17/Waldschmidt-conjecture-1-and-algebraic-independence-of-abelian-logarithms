import Q484.Unnumbered.CommonLayer
import Q484.Tensor.VariableBox

namespace Q484.QuantTheta
open Q484.Tensor Q484.MovingCompare Q484.Stopping
open scoped Classical

set_option maxHeartbeats 1600000
theorem commonCube {d k N : ℕ} {S : AddSubgroup ((Fin k → Fin d) → ZMod N)}
    {D η θ : ℝ} {W : Submodule ℚ ((Fin k → Fin d) → ℚ)}
    (hd : 0 < d) (hk : 0 < k) (hD : 1 ≤ D) (hη : 0 < η) (hθ : 0 < θ) (h : commonSatisfies θ S D η W) :
    let idx := ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
    let t := (1+θ)*exponent d k*k
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      ∃ q : ℕ, 0 < q ∧ (∀ i, ‖(v i).val‖ * D^(t+η/(2*w)) ≤ q) ∧
      (∀ m : ℕ, Fintype.card (Fin w → Fin (m*q)) = m^w * q^w) ∧
      ∀ (n : ℕ) (f : Fin w → ℝ) (M ε : ℝ), 0 < M → ε ≤ η/(4*w) →
      (∀ i, |f i| ≤ M * ‖(v i).val‖ * D^(t+ε)) →
      let Q := (q : ℝ)^w
      ((n : ℝ) * (η/2 * Real.log D - w) ≤ Real.log ((⌈idx/Q⌉₊ : ℝ)^n) ∧
        0 < Q ∧ Real.log (Q/idx) ≤ -(η/2 * Real.log D - w)) ∧
      (∑ i, |f i| / (M*q)) + Q/idx ≤
        (w : ℝ) * D^(-(η/(4*w))) + (2 : ℝ)^w * D^(-η/2) := by
  intro idx t
  obtain ⟨w,hw,v,R,hR,hb⟩ := h.2
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => ‖(v i).val‖)
    (show (Finset.univ : Finset (Fin w)).Nonempty from ⟨⟨0,hw⟩,Finset.mem_univ _⟩)
  let e := Fintype.equivFin (Fin k → Fin d)
  let x := fun r => (v j).val (e.symm r)
  have hx : x ≠ 0 := by
    intro hz
    apply v.ne_zero j
    apply Subtype.ext
    funext l
    simpa [x] using congrFun hz (e l)
  have he : ‖x‖ = ‖(v j).val‖ := by
    apply le_antisymm
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r =>
        norm_le_pi_norm (v j).val (e.symm r)
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
      intro i
      simpa [x] using norm_le_pi_norm x (e i)
  have hm (i : Fin w) : ‖(v i).val‖ ≤ ‖x‖ := he.symm ▸ hj i (Finset.mem_univ i)
  have ha : 0 < exponent d k := by unfold exponent; positivity
  have ht : 0 ≤ t := by unfold t; positivity
  have hp := zero_lt_one.trans_le hD
  have hp' := norm_pos_iff.mpr hx
  have budget : D^(η+t*w) * ‖x‖^w ≤ idx :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp'.le (he.le.trans (hR j)) w)
      (Real.rpow_nonneg hp.le _)).trans hb
  have hi : 0 < idx := lt_of_lt_of_le (by positivity) budget
  let q := ⌈‖x‖ * D^(t+η/(2*w))⌉₊
  refine ⟨w, hw, v, q, Nat.ceil_pos.mpr (by positivity), fun i =>
    (mul_le_mul_of_nonneg_right (hm i) (by positivity)).trans (Nat.le_ceil _), ?_, ?_⟩
  · intro m
    simp [Fintype.card_fun, mul_pow]
  intro n f M ε hM hε hf
  have hl := Real.log_le_log (by positivity) budget
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hp] at hl
  have hlog : (t*w+η)*Real.log D + Real.log (∏ _i : Fin w, ‖x‖) ≤ Real.log idx := by
    simpa [add_comm] using hl
  have hh := variable_box (fun _ : Fin w => x) f n k hw (fun _ => hx) hD hM hθ ha hη hi
    (le_refl (t*w)) hlog hε (fun i => (hf i).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm i) hM.le) (by positivity)))
  simpa [sideMultiplier,q,t] using hh

#print axioms commonCube
end Q484.QuantTheta
