import Q484.Unnumbered.AppBSpectrumSumN7

namespace Q484.Unnumbered
open Real
open scoped Classical

theorem appBRankSumN7 {d : ℕ} {α : Type*} [Fintype α]
    (A : α → Matrix (Fin d) (Fin d) ℝ) :
    (∑ a, A a).rank ≤ ∑ a, (A a).rank := by
  have dec : ∀ a, ∃ U : Matrix (Fin d) (Fin (A a).rank) ℝ,
      ∃ V : Matrix (Fin (A a).rank) (Fin d) ℝ, U * V = A a := by
    intro a
    obtain ⟨U,V,_,_,hu,_,_⟩ := Q484.Rank.rankFactor (A a)
    exact ⟨U,V,hu⟩
  choose U V eq using dec
  let L : Matrix (Fin d) (Σ a, Fin (A a).rank) ℝ := fun i b => U b.1 i b.2
  let R : Matrix (Σ a, Fin (A a).rank) (Fin d) ℝ := fun b j => V b.1 b.2 j
  have prod : L * R = ∑ a, A a := by
    ext i j
    rw [Matrix.mul_apply, Fintype.sum_sigma, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun a _ =>
      congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j) (eq a)
  rw [← prod]
  exact (Matrix.rank_mul_le_left L R).trans (by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using L.rank_le_card_width)

theorem appBPriceDirectN7 {d : ℕ} {α : Type*} [Fintype α]
    (A : α → Matrix (Fin d) (Fin d) ℝ)
    (C : Matrix (Fin d) (Fin d) ℝ) (hs : C = ∑ a, A a)
    {b Δ : ℝ} (hΔ : 2 ≤ Δ)
    (each : ∀ a, A a ≠ 0 → 2 * (log ((A a).rank : ℝ) / log 2) ≤ b)
    (q : RealSpectrumN6) (hn : C ≠ 0) :
    2 * (log (q.value C) / log 2) ≤ b + Δ * Real.logb 2 (Fintype.card α) := by
  have pos : 0 < C.rank := by
    by_contra! hz
    obtain ⟨U,V,_,_,hu,_,_⟩ := Q484.Rank.rankFactor C
    haveI : IsEmpty (Fin C.rank) := ⟨fun i => (Nat.not_lt_of_ge (Nat.le_trans hz (Nat.zero_le i.val))) i.isLt⟩
    apply hn
    rw [← hu]
    ext i j
    simp [Matrix.mul_apply]
  have ha : Nonempty α := by
    by_contra he
    letI : IsEmpty α := not_nonempty_iff.mp he
    exact hn (by simpa using hs)
  obtain ⟨a,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun i => (A i).rank)
    (Finset.univ_nonempty : (Finset.univ : Finset α).Nonempty)
  have bound : C.rank ≤ Fintype.card α * (A a).rank := by
    rw [hs]
    refine (appBRankSumN7 A).trans ?_
    simpa using (Finset.sum_le_sum maximal :
      (∑ i, (A i).rank) ≤ ∑ _i : α, (A a).rank)
  have pa : 0 < (A a).rank := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, mul_zero] at bound
    exact (not_lt_of_ge bound) pos
  have ne : A a ≠ 0 := by intro h; simp [h] at pa
  have pc : 0 < Fintype.card α := Fintype.card_pos
  have mono := Real.log_le_log (by exact_mod_cast pos : (0 : ℝ) < C.rank)
    (show (C.rank : ℝ) ≤ (Fintype.card α : ℝ) * (A a).rank by exact_mod_cast bound)
  rw [Real.log_mul (by positivity) (by positivity)] at mono
  have two : 0 < log 2 := Real.log_pos (by norm_num)
  have cost := div_le_div_of_nonneg_right mono two.le
  rw [add_div] at cost
  have lg : 0 ≤ log (Fintype.card α : ℝ) / log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast pc)) two.le
  rw [realSpectrumRankN6, Real.logb]
  linarith only [cost, each a ne, mul_le_mul_of_nonneg_right hΔ lg]

#print axioms appBRankSumN7
#print axioms appBPriceDirectN7
end Q484.Unnumbered
