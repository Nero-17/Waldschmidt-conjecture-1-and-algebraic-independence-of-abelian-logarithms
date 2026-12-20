import Q484.CrystalFull.JointWindow
import Q484.CrystalFull.JointWindowGrid
import Q484.Scales.CoordinateSize
import Q484.Scales.CriterionDegree
import Q484.Scales.Paper

namespace Q484.CrystalFull
open Q484.Scales Q484.JointCrystal Q484.Crystal Q484.General Filter
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem joint_interpolation {α : Type} [Fintype α] [DecidableEq α]
    {e : α} {w : α → ℂ} {G : Set (α → ℤ)} {k l b d : ℕ}
    {j q : ℕ → ℕ} {S : ℕ → Finset ℕ}
    (hb : 0 < b) (hk : 0 < k)
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e w G k l b d r (j r) (q r) (S r))
    {ι κ : Type} [Fintype (MarkIndex ι κ ⊕ Fin 5)]
    (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) (u v h : ℕ) (x c : ℝ) :
    let D := u + (3+1+v) + 1
    ∀ᶠ r in atTop,
      let F := stageSystem w G d (level b d) (cutoff b) r (j r)
      let m := Q484.Main.sampledIndex F (S r) (q r)
      (∀ t n z : ℕ, t ≤ m^u →
        (n : ℝ) ≤ precision x m (degree b r (j r)) * smoothR m ^ c →
        z ≤ m^v → t*((n+1)*z) < m^D) ∧
      (∃ y : Node ι κ (m^D), ∀ i, (y i).val = a i) ∧
      Fintype.card (Node ι κ (m^D)) * m^h ≤ 2^(auxU k m / 2) ∧
      prevBits b r (j r) ≤ m^3 ∧
      ∃ y ∈ Q484.Stopping.equationSpace ℂ F, ‖w-y‖ ≤ ((2:ℝ)^((m/2)^5))⁻¹ := by
  intro D
  have scale := conditioned_scales
    (F := fun r => stageSystem w G d (level b d) (cutoff b) r (j r))
    (P := S) (q := q) (k := k) (p := l) (e := e) (x := w)
    hb (sel.mono fun _ s => s.stage) (sel.mono fun _ s => s.sampling)
  filter_upwards [sel,eventually_ge_atTop 1,
    criterion_degree scale.m_top scale.D_top scale.log_D scale.log_R x c,
    scale.m_top.eventually (joint_window_grid hk u 3 v a),
    scale.m_top.eventually (coordinate_half hk (D * Fintype.card (MarkIndex ι κ ⊕ Fin 5) + h))]
    with r s hr hn grid size
  intro F m
  have near := selected_index_close hb hr s
  refine ⟨fun t n z ht hn' hz => grid.1 t n z ht (Nat.le_of_succ_le (hn n hn').1) hz,
    grid.2.1, ?_, near.2⟩
  rw [show Fintype.card (Node ι κ (m^D)) =
      (m^D)^Fintype.card (MarkIndex ι κ ⊕ Fin 5) by
        simp only [Node,Fintype.card_fun,Fintype.card_fin], ← pow_mul, ← pow_add]
  exact size

end Q484.CrystalFull
