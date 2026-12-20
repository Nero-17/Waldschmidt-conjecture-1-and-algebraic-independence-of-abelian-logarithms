import Q484.JointCrystal.CurveTailScale
import Q484.Scales.CriterionBudget

namespace Q484.CrystalFull
open Q484 Q484.Scales Q484.General Q484.JointCrystal Q484.Stopping Filter

/-- The current cutoff accommodates every fixed power of the orbit index
lower bound. The previous rows use a much smaller exponent. -/
theorem joint_degree_cutoff {b d r j C : ℕ} (hb : 0 < b) (hr : 1 ≤ r)
    (hj : j < d) (hC : C ≤ r) :
    (degree b r j)^C ≤ 2^((window b r j)^2) ∧
    2^((window b r j)^2) ≤ level b d r := by
  have hstep := step_pos hb j
  have hprod : Scales.count b r j * C ≤ window b r j := by
    apply (Nat.mul_le_mul_left _ hC).trans
    unfold Scales.count window
    rw [← pow_succ]
    apply Nat.pow_le_pow_right hr
    have h := Nat.mul_le_mul_right (step b j) (show 2 ≤ 4*b by omega)
    omega
  constructor
  · unfold degree
    rw [← pow_mul]
    apply (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := window b r j)).le _).trans
    rw [← pow_mul, sq]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hprod)
  · unfold window level
    rw [← pow_mul, show 4*b*step b j*2 = 8*b*step b j by ring]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hr (cap_gt hb hj.le).le)

set_option maxHeartbeats 1200000 in
theorem joint_selected_window {α : Type} [Fintype α] [DecidableEq α]
    {e : α} {w : α → ℂ} {G : Set (α → ℤ)} {k l b d r j q C : ℕ} {S : Finset ℕ}
    (hb : 0 < b) (hr : 1 ≤ r) (hC : C ≤ r)
    (sel : DenseSelectedAt e w G k l b d r j q S) :
    let F := stageSystem w G d (level b d) (cutoff b) r j
    let m := Q484.Main.sampledIndex F S q
    (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2^prevBits b r j) ∧
    prevBits b r j ≤ m^3 ∧
    (degree b r j)^C ≤ 2^((window b r j)^2) ∧
    2^((window b r j)^2) ≤ level b d r ∧
    level b d r ≤ Q484.Main.stageSize d (level b d r) j ∧
    Q484.Main.stageSize d (level b d r) j ≤ m ∧
    m ≤ 2 * Q484.Main.stageSize d (level b d r) j ∧
    ∃ v ∈ equationSpace ℂ F, ‖w-v‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ := by
  intro F m
  obtain ⟨lower,bits,near⟩ := selected_index_close hb hr sel
  obtain ⟨deg,cut⟩ := joint_degree_cutoff hb hr sel.stage hC
  exact ⟨sel.rows,bits,deg,cut,Q484.Main.stageSize_ge _ _ _ (one_le_pow₀ (by decide)),
    lower,sel.sampling.2.2.2.2.1,near⟩

end Q484.CrystalFull
