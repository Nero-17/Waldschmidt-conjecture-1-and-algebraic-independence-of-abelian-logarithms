import Q484.Scales.Paper
namespace Q484.CompareFull.Split

theorem chosenTowerCap (m b₀ a₀ : ℕ) (R P A : ℝ) (hr : 2 ≤ R) (hm : (m:ℝ) ≤ P)
    (ha : ((max (b₀+a₀+270) (2*b₀+95)+3:ℕ):ℝ) ≤ A) :
    let costU := (m:ℝ)*R^(b₀+a₀+200)*R^70
    let polyCost := P*R^(b₀+14)*R^(b₀+11)*R^70
    let lim := P*R^(A-1)
    costU + 2*polyCost ≤ lim ∧ polyCost ≤ lim ∧ (m:ℝ)*R^(b₀+a₀+271) ≤ lim := by
  intro costU polyCost lim
  let n := max (b₀+a₀+270) (2*b₀+95)
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hp := (Nat.cast_nonneg m (α:=ℝ)).trans hm
  have hu : costU ≤ P*R^n := by
    unfold costU
    rw [mul_assoc, ← pow_add]
    exact mul_le_mul hm (pow_le_pow_right₀ hr₁ (le_max_left ..)) (by positivity) hp
  have ht : polyCost ≤ P*R^n := by
    unfold polyCost
    rw [mul_assoc, ← pow_add, mul_assoc, ← pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (by unfold n; omega)) hp
  have hn : ((n+2:ℕ):ℝ) ≤ A-1 := by
    change ((n+3:ℕ):ℝ) ≤ A at ha
    push_cast at ha ⊢
    linarith
  have hh : P*R^(n+2) ≤ lim := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr₁ hn) hp
  have hh' : 3*(P*R^n) ≤ lim := by
    apply le_trans _ hh
    rw [pow_add, ← mul_assoc, mul_comm 3]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have hz : 0 ≤ P*R^n := by positivity
  refine ⟨by linarith only [hu,ht,hh'],by linarith only [ht,hh',hz],?_⟩
  exact le_trans (mul_le_mul hm (pow_le_pow_right₀ hr₁
    (show b₀+a₀+271 ≤ n+2 by unfold n; omega)) (by positivity) hp) hh
#print axioms chosenTowerCap
end Q484.CompareFull.Split
