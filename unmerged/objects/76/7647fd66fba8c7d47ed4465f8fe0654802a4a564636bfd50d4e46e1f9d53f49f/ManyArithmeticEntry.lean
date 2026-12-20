import Q484.JointCrystal.ManyArithmetic

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout MvPolynomial
noncomputable section

variable {σ P K : Type} [Fintype σ] [DecidableEq σ]
    [NormedField P] [CharZero P] [NormedField K] {N : ℕ}

theorem many_direction_bound (k : ℕ) (w : Fin k → Letter σ) :
    ‖pureCoordinates k (manyDirection σ P) w‖ ≤ 1 := by
  unfold pureCoordinates
  rw [norm_prod]
  have h (i : Fin k) : ‖manyDirection σ P (w i)‖ ≤ 1 := by
    simp [manyDirection, Matrix.one_apply] <;> split <;> simp
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (mul_le_of_le_one_right (norm_nonneg _) ih).trans (h i)

/-- Comparing one entry in a common ambient field avoids assuming the
whole field of the true parameters embeds in each finite completion. -/
theorem many_receiving_entry
    (k : ℕ) (B : σ → Frame P) (a : ManyNode σ N) (fp fa : P)
    (h : manyReceivingJet k B a fp fa =
      pureCoordinates (2*k) (manyDirection σ P))
    (τ : K →+* P) (ht : ∀ x, ‖τ x‖ = ‖x‖)
    (ultra : ∀ x y : P, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (x y : K) (u v : (Fin (2*k) → Letter σ) → P)
    (hx : τ x = ∑ w, u w * pureCoordinates (2*k) (manyDirection σ P) w)
    (hy : τ y = ∑ w, v w * manyReceivingJet k B a fp fa w)
    (δ : ℝ) (hd : 0 ≤ δ) (he : ∀ w, ‖u w - v w‖ ≤ δ) :
    ‖x - y‖ ≤ δ := by
  rw [← ht, map_sub, hx, hy, h, ← Finset.sum_sub_distrib]
  generalize (Finset.univ : Finset (Fin (2*k) → Letter σ)) = s
  induction s using Finset.induction_on with
  | empty => simpa using hd
  | @insert w s hw ih =>
    rw [Finset.sum_insert hw, ← sub_mul]
    apply (ultra _ _).trans
    refine max_le ?_ ih
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (many_direction_bound _ w)).trans (he w)

end
end Q484.JointCrystal

