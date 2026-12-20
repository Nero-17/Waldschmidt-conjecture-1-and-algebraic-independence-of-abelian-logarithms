import Q484.JointCrystal.Comparison
import Q484.Scales.CriterionBudget

namespace Q484.CrystalFull
open Q484.Scales Q484.JointCrystal Q484.Crystal Filter
open scoped Classical

/-- A single side length works simultaneously for every permitted interpolation
order. All labelled nodes together fit in the auxiliary binary register. -/
theorem joint_window_grid {k : ℕ} (hk : 0 < k) (u v w : ℕ)
    {ι κ : Type} [Fintype (MarkIndex ι κ ⊕ Fin 5)]
    (a : MarkIndex ι κ ⊕ Fin 5 → ℕ) :
    let D := u + (v+1+w) + 1
    ∀ᶠ m : ℕ in atTop,
      (∀ t n d : ℕ, t ≤ m^u → n ≤ m^v → d ≤ m^w → t*((n+1)*d) < m^D) ∧
      (∃ z : Node ι κ (m^D), ∀ i, (z i).val = a i) ∧
      Fintype.card (Node ι κ (m^D)) ≤ 2^(auxU k m) := by
  intro D
  have ha : ∀ᶠ m : ℕ in atTop, ∀ i, a i < m :=
    eventually_all.mpr fun i => eventually_gt_atTop (a i)
  filter_upwards [ha, eventually_ge_atTop 1, criterion_grid_budget hk u v w
    (Fintype.card (MarkIndex ι κ ⊕ Fin 5))] with m hm hm1 hbudget
  refine ⟨fun t n d ht hn hd => (hbudget t n d ht hn hd).1, ?_, ?_⟩
  · have hle : m ≤ m^D := by
      simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ D by unfold D; omega)
    exact ⟨fun i => ⟨a i,(hm i).trans_le hle⟩,fun _ => rfl⟩
  · rw [show Fintype.card (Node ι κ (m^D)) =
        (m^D)^Fintype.card (MarkIndex ι κ ⊕ Fin 5) by
          simp only [Node,Fintype.card_fun,Fintype.card_fin], ← pow_mul]
    exact (hbudget 0 0 0 (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)).2

end Q484.CrystalFull
