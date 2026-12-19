import Q484.QuantFull.TowerScaleBound
namespace Q484.QuantTheta
noncomputable section

def layerW (d g : ℕ) := max (64*(g+5)+1) (2*max 41 (d+3)+1)

def layerB (d w : ℕ) : ℝ :=
  ((max (6*(d+w+50)+131) (towerLargeExponent d w+131) : ℕ) : ℝ)

theorem layerW_bounds (d g : ℕ) :
    1 ≤ layerW d g ∧ max 41 (d+3) + max 41 (d+3) + 1 ≤ layerW d g ∧
    64*(g+5)+1 ≤ layerW d g := by
  unfold layerW
  omega

theorem layerB_bounds (d w : ℕ) :
    43 ≤ layerB d w ∧ ((towerLargeExponent d w+130:ℕ):ℝ) ≤ layerB d w + 2 ∧
    ((6*(d+w+50)+130:ℕ):ℝ) ≤ layerB d w - 1 ∧
    ((towerLargeExponent d w+130:ℕ):ℝ) ≤ layerB d w - 1 := by
  have h₁ : ((6*(d+w+50)+131:ℕ):ℝ) ≤ layerB d w :=
    Nat.cast_le.mpr (le_max_left _ _)
  have h₂ : ((towerLargeExponent d w+131:ℕ):ℝ) ≤ layerB d w :=
    Nat.cast_le.mpr (le_max_right _ _)
  push_cast at h₁ h₂ ⊢
  have h := Nat.cast_nonneg (α := ℝ) (towerLargeExponent d w)
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

#print axioms layerW_bounds
#print axioms layerB_bounds
end
end Q484.QuantTheta
