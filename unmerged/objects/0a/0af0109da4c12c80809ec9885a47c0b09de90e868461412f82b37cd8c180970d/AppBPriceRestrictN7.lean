import Q484.Unnumbered.AppBSpectrumActualN7
namespace Q484.Unnumbered
open Real
open scoped Classical
theorem appBPriceRestrictN7 {d n : ℕ} {b : ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (L : Matrix (Fin d) (Fin n) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin n) (Fin d) ℝ)
    (eq : A = L * M * R)
    (price : M ≠ 0 → 2 * (log (M.rank : ℝ) / log 2) ≤ b) :
    A ≠ 0 → 2 * (log (A.rank : ℝ) / log 2) ≤ b := by
  intro hn
  have hm : M ≠ 0 := by
    intro hz
    exact hn (by simp [eq, hz])
  have hr : A.rank ≤ M.rank := by
    rw [eq]
    exact (Matrix.rank_mul_le_left (L * M) R).trans (Matrix.rank_mul_le_right L M)
  have hp : 0 < A.rank := by
    by_contra! hz
    obtain ⟨U,V,_,_,hu,_,_⟩ := Q484.Rank.rankFactor A
    haveI : IsEmpty (Fin A.rank) :=
      ⟨fun i => (Nat.not_lt_of_ge (Nat.le_trans hz (Nat.zero_le i.val))) i.isLt⟩
    apply hn
    rw [← hu]
    ext i j
    simp [Matrix.mul_apply]
  have hlog := Real.log_le_log
    (by exact_mod_cast hp : (0 : ℝ) < A.rank)
    (by exact_mod_cast hr : (A.rank : ℝ) ≤ M.rank)
  exact le_trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlog (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le)
      (by norm_num : (0 : ℝ) ≤ 2)) (price hm)
#print axioms appBPriceRestrictN7
theorem appBPriceFamilyN7 {m lam E : ℕ} {δ Δ : ℝ} (hΔ : 2 ≤ Δ)
    (accepted : (Σ k : Fin (m+1), Fin k.val → Bool) → Prop)
    (width : {d // accepted d} → ℕ) (hw : ∀ d, width d ≤ lam)
    (j : {d // accepted d} → ℤ)
    (A : ∀ d : {d // accepted d}, (Fin (width d) → Bool) →
      Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (C : Matrix (Fin (2^E)) (Fin (2^E)) ℝ)
    (hs : C = ∑ d, ∑ w, (2 : ℝ) ^ j d • A d w)
    (factor : ∀ d w, ∃ (n : ℕ) (L : Matrix (Fin (2^E)) (Fin n) ℝ)
      (M : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin n) (Fin (2^E)) ℝ),
      A d w = L * M * R ∧
      (M ≠ 0 → 2 * (log (M.rank : ℝ) / log 2) ≤ 2 * (E : ℝ) - δ * E)) :
    C ≠ 0 → ∃ terms : ℕ, 0 < terms ∧ terms < 2^(m+1+lam) ∧
      sSup (Set.range (fun q : RealSpectrumN6 => 2 * (log (q.value C) / log 2))) ≤
        2 * (E : ℝ) - δ * E + Δ * Real.logb 2 terms := by
  refine appBSpectrumActualN7 hΔ accepted width hw j A C hs ?_
  intro d w
  obtain ⟨n,L,M,R,eq,price⟩ := factor d w
  exact appBPriceRestrictN7 _ L M R eq price
#print axioms appBPriceFamilyN7
end Q484.Unnumbered

