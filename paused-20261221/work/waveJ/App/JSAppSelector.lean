import Mathlib
namespace Q484.Crystal.NeroFirstCopy
open scoped Classical
open Real

/-- Appendix B 5103–5105. The same label is copied at every fork. -/
theorem selector_contraction25 {V S α E : Type} [Fintype V] [Fintype α]
    [Nonempty S] (e : S → V) (y : S → α)
    (edges : Finset E) (src dst : E → V) (root : V)
    (connected : ∀ v, Relation.ReflTransGen
      (fun a b => ∃ k ∈ edges,
        (src k = a ∧ dst k = b) ∨ (src k = b ∧ dst k = a)) root v) :
    (∑ f : V → α, if f ∘ e = y then
      (∏ k ∈ edges, if f (src k) = f (dst k) then (1 : ℝ) else 0) else 0) =
      if ∀ i j, y i = y j then (1 : ℝ) else 0 := by
  have prod (f : V → α) :
      (∏ k ∈ edges, if f (src k) = f (dst k) then (1 : ℝ) else 0) =
      if ∀ i j, f i = f j then 1 else 0 := by
    by_cases h : ∀ k ∈ edges, f (src k) = f (dst k)
    · have hr (v : V) : f v = f root := by
        induction connected v with
        | refl => rfl
        | tail _ step ih =>
          obtain ⟨k, hk, pair⟩ := step
          rcases pair with ⟨ha, hb⟩ | ⟨hb, ha⟩
          · rw [← hb, ← h k hk, ha]
            exact ih
          · rw [← hb, h k hk, ha]
            exact ih
      rw [if_pos (show ∀ i j, f i = f j from fun i j => (hr i).trans (hr j).symm)]
      exact Finset.prod_eq_one (fun k hk => if_pos (h k hk))
    · rw [if_neg (show ¬ ∀ i j, f i = f j from fun hf => h (fun k _ => hf _ _))]
      push_neg at h
      obtain ⟨k,hk,hn⟩ := h
      exact Finset.prod_eq_zero hk (if_neg hn)
  simp only [prod, ← ite_and]
  obtain ⟨s⟩ := ‹Nonempty S›
  by_cases h : ∀ i j, y i = y j
  · rw [if_pos h, Finset.sum_eq_single (fun _ : V => y s)]
    · have he : (fun _ : V => y s) ∘ e = y := funext fun i => h s i
      exact if_pos ⟨he, fun _ _ => rfl⟩
    · intro f _ hf
      apply if_neg
      rintro ⟨hy, hc⟩
      apply hf
      funext v
      exact (hc v (e s)).trans (congrFun hy s)
    · simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro f _
    apply if_neg
    rintro ⟨hy, hc⟩
    apply h
    intro i j
    exact (congrFun hy i).symm.trans ((hc (e i) (e j)).trans (congrFun hy j))

theorem selector_cost25 {E : Type*} (edges : Finset E)
    (length : E → ℝ) (j : ℕ) (L B : ℝ)
    (hL : ∑ e ∈ edges, length e = L) (hpos : 0 ≤ L)
    (hj : 0 < j) (hB : (j : ℝ) ≤ (2 : ℝ) ^ B) :
    (∑ e ∈ edges, length e * (log (j : ℝ) / log 2)) =
      L * (log (j : ℝ) / log 2) ∧
    (∑ e ∈ edges, length e * (log (j : ℝ) / log 2)) ≤ L * B := by
  rw [← Finset.sum_mul, hL]
  refine ⟨rfl, mul_le_mul_of_nonneg_left ?_ hpos⟩
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  have h := Real.log_le_log (Nat.cast_pos.mpr hj) hB
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  exact h
end Q484.Crystal.NeroFirstCopy
