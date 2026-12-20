import Q484.Unnumbered.AppBTotalTailN7
import Q484.Unnumbered.AppBPriceRestrictN7
namespace Q484.Unnumbered
open Real
open scoped Classical
theorem appBBlockCountN7 {n : ℕ} {P : Type*} (paths : Fin n → Finset P) {u v X err : ℝ}
    (blocks : (n : ℝ) ≤ (2 : ℝ)^u)
    (perBlock : ∀ i, ((paths i).card : ℝ) ≤ (2 : ℝ)^v)
    (price : u + v ≤ X + err) :
    ((∑ i, (paths i).card : ℕ) : ℝ) ≤ (2 : ℝ)^(X + err) := by
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i : Fin n, (2 : ℝ)^v := Finset.sum_le_sum (fun i _ => perBlock i)
    _ = (n : ℝ) * (2 : ℝ)^v := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ)^u * (2 : ℝ)^v := mul_le_mul_of_nonneg_right blocks (by positivity)
    _ = (2 : ℝ)^(u + v) := (Real.rpow_add (by norm_num : (0 : ℝ) < 2) u v).symm
    _ ≤ (2 : ℝ)^(X + err) := Real.rpow_le_rpow_of_exponent_le (by norm_num) price

theorem appBPriceSourceN7 {n E : ℕ} {δ : ℝ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (bound : (M.rank : ℝ) ≤ (2 : ℝ) ^ ((1 - δ / 2) * (E : ℝ))) :
    M ≠ 0 → 2 * (log (M.rank : ℝ) / log 2) ≤ 2 * (E : ℝ) - δ * E := by
  intro hn
  have hp : 0 < M.rank := by
    by_contra! hz
    obtain ⟨U,V,_,_,hu,_,_⟩ := Q484.Rank.rankFactor M
    haveI : IsEmpty (Fin M.rank) :=
      ⟨fun i => (Nat.not_lt_of_ge (Nat.le_trans hz (Nat.zero_le i.val))) i.isLt⟩
    apply hn
    rw [← hu]
    ext i j
    simp [Matrix.mul_apply]
  have hlog := Real.log_le_log (by exact_mod_cast hp : (0 : ℝ) < M.rank) bound
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
  have h' := (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hlog
  linarith only [h']

theorem appBPriceTwoSidedN7 {ι : Type}
    (T e E : ι → ℕ) (P k p : ℕ)
    (hP : 0 < P) (hk : 0 < k) (hp : 0 < p)
    (he : ∀ i, e i = T i * P)
    (hE : ∀ i, E i = k * p * T i) :
    ∃ A : ℕ, 0 < A ∧ ∀ i, E i ≤ A * e i ∧ e i ≤ P * E i := by
  have hkp : 0 < k * p := Nat.mul_pos hk hp
  refine ⟨k * p, hkp, ?_⟩
  intro i
  rw [he i, hE i]
  constructor
  · apply Nat.mul_le_mul_left
    simpa only [mul_one] using Nat.mul_le_mul_left (T i) (show 1 ≤ P from hP)
  · rw [mul_comm (T i) P]
    apply Nat.mul_le_mul_left
    simpa only [one_mul] using Nat.mul_le_mul_right (T i) (show 1 ≤ k * p from hkp)
#print axioms appBPriceSourceN7
#print axioms appBPriceTwoSidedN7
#print axioms appBBlockCountN7
end Q484.Unnumbered
