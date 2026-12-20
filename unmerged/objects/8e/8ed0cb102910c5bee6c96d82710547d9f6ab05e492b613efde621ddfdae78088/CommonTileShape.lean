import Mathlib
namespace Q484.Signed

/-- One rectangular shape for all local models, with at most two small
multiplicative losses. The family need not be finite. -/
theorem commonTileShape {t A V : ℕ} (ht : 0 < t) (hA : 0 < A)
    (hV : A*t*t ≤ V) :
    ∃ C R : ℕ, 0 < C ∧ 0 < R ∧ C = A*(t+1) ∧ V ≤ C*R ∧
      t^2*(C*R) ≤ (t+1)^2*V ∧
      ∀ a b : ℕ, 0 < a → a ≤ A → a*b ≤ V →
        ∃ chunks : ℕ, 0 < chunks ∧ a*chunks ≤ C ∧ b ≤ chunks*R := by
  let C := A*(t+1)
  let R := V/(A*t)+1
  have hat : 0 < A*t := Nat.mul_pos hA ht
  have hCR : V < A*t*R := by
    rw [show R = V/(A*t)+1 from rfl, Nat.mul_add, Nat.mul_one, Nat.mul_comm (A*t)]
    have h := Nat.mod_lt V hat
    have h₁ := Nat.mod_add_div V (A*t)
    rw [Nat.mul_comm (A*t)] at h₁
    omega
  have hR : A*t*R ≤ V+A*t := by
    unfold R
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (A*t)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self V (A*t)) _
  refine ⟨C,R,by unfold C; positivity,by unfold R; omega,rfl,
    hCR.le.trans (Nat.mul_le_mul_right R (Nat.mul_le_mul_left A (Nat.le_succ t))),?_,?_⟩
  · calc
      t^2*(C*R) = (t+1)*(t*(A*t*R)) := by unfold C; ring
      _ ≤ (t+1)*(t*(V+A*t)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hR)
      _ = (t+1)*(t*V+A*t*t) := by ring
      _ ≤ (t+1)*(t*V+V) := Nat.mul_le_mul_left _ (Nat.add_le_add_left hV _)
      _ = (t+1)^2*V := by ring
  · intro a b ha hmax hv
    have hlo : A*t ≤ a*(C/a) := by
      have h := Nat.mod_add_div C a
      have h₂ := Nat.mod_lt C ha
      unfold C
      unfold C at h h₂
      rw [Nat.mul_add, Nat.mul_one] at *
      omega
    refine ⟨C/a, by by_contra hn; have hh : C/a = 0 := by omega; rw [hh,Nat.mul_zero] at hlo; omega, ?_, ?_⟩
    · rw [Nat.mul_comm]; exact Nat.div_mul_le_self C a
    · apply Nat.le_of_mul_le_mul_left _ ha
      rw [← Nat.mul_assoc]
      exact hv.trans (hCR.le.trans (Nat.mul_le_mul_right _ hlo))

end Q484.Signed

