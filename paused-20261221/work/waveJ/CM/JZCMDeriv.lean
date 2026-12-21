import Mathlib
namespace Q484.JointCrystal
def cmJet {F : Type*} [Field F] (x y b g : F) : ℕ → ℕ → ℕ → ℕ → F
  | 0, i, j, k => x^i * y^j * b^k
  | n+1, i, j, k =>
      (i : F) * cmJet x y b g n (i-1) (j+1) k +
      (j : F) * 6 * cmJet x y b g n (i+2) (j-1) k -
      (j : F) * (g/2) * cmJet x y b g n i (j-1) k +
      (k : F) * cmJet x y b g n (i+1) j (k-1)

theorem cmJet_map {F E : Type*} [Field F] [Field E] (σ : F →+* E)
    (x y b g : F) (n i j k : ℕ) :
    σ (cmJet x y b g n i j k) = cmJet (σ x) (σ y) (σ b) (σ g) n i j k := by
  induction n generalizing i j k with
  | zero => simp [cmJet]
  | succ n ih => simp [cmJet, ih, map_ofNat]

variable {K : Type*} [NormedField K]
theorem cmJet_bound (hu : ∀ u v : K, ‖u+v‖ ≤ max ‖u‖ ‖v‖)
    (x y b g : K) (M : ℝ) (hM : 1 ≤ M)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hb : ‖b‖ ≤ M) (hg : ‖g/2‖ ≤ M)
    (n i j k : ℕ) :
    ‖cmJet x y b g n i j k‖ ≤ M^(i+j+k+n) := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hnat (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ]
      exact (hu _ _).trans (max_le ih (le_of_eq norm_one))
  have small (u v : K) (h : ‖u‖ ≤ 1) : ‖u*v‖ ≤ ‖v‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) h
  induction n generalizing i j k with
  | zero =>
    simp only [cmJet, Nat.add_zero, norm_mul, norm_pow, pow_add]
    exact mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx i)
        (pow_le_pow_left₀ (norm_nonneg _) hy j) (by positivity) (by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hb k) (by positivity) (by positivity)
  | succ n ih =>
    rw [cmJet, sub_eq_add_neg]
    refine (hu _ _).trans (max_le ?_ ?_)
    · refine (hu _ _).trans (max_le ?_ ?_)
      · refine (hu _ _).trans (max_le ?_ ?_)
        · exact (small _ _ (hnat i)).trans
            ((ih (i-1) (j+1) k).trans (pow_le_pow_right₀ hM (by omega)))
        · by_cases hj : j = 0
          · subst j
            simp only [Nat.cast_zero, zero_mul, norm_zero]
            exact pow_nonneg hM0 _
          have h6 : ‖(6 : K)‖ ≤ 1 := by simpa using hnat 6
          have hc : ‖(j : K)*6‖ ≤ 1 := (small _ _ (hnat j)).trans h6
          exact (small _ _ hc).trans
            ((ih (i+2) (j-1) k).trans (pow_le_pow_right₀ hM (by omega)))
      · rw [norm_neg, norm_mul]
        refine (mul_le_mul ((small _ _ (hnat j)).trans hg)
          (ih i (j-1) k) (norm_nonneg _) hM0).trans ?_
        rw [← pow_succ']
        exact pow_le_pow_right₀ hM (by omega)
    · exact (small _ _ (hnat k)).trans
        ((ih (i+1) j (k-1)).trans (pow_le_pow_right₀ hM (by omega)))

def cmHpLog (x y b g : K) : ℕ → K
  | 0 => 0
  | 1 => -b
  | n+2 => -(cmJet x y b g n 1 0 0 / ((n+2).factorial : K))

theorem cmHpLog_bound (hu : ∀ u v : K, ‖u+v‖ ≤ max ‖u‖ ‖v‖)
    (x y b g : K) (M P : ℝ) (hM : 1 ≤ M) (hP : 1 ≤ P)
    (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (hb : ‖b‖ ≤ M) (hg : ‖g/2‖ ≤ M)
    (hf : ∀ n : ℕ, ‖(n.factorial : K)⁻¹‖ ≤ P^n) (h : ℕ) :
    ‖cmHpLog x y b g h‖ ≤ (M*P)^h := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  match h with
  | 0 => simp [cmHpLog]
  | 1 =>
    rw [cmHpLog, norm_neg, pow_one]
    exact hb.trans (le_mul_of_one_le_right hM0 hP)
  | n+2 =>
    rw [cmHpLog, norm_neg, div_eq_mul_inv, norm_mul, mul_pow]
    exact mul_le_mul ((cmJet_bound hu x y b g M hM hx hy hb hg n 1 0 0).trans
      (pow_le_pow_right₀ hM (by omega))) (hf _) (norm_nonneg _) (pow_nonneg hM0 _)
end Q484.JointCrystal

