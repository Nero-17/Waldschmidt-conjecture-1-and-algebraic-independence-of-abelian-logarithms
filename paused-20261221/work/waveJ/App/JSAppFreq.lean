import Q484.Unnumbered.RectSep
namespace Q484.Tensor
open Q484.Stopping
open scoped Classical

/-- Appendix A 4990–4995. Lagrange interpolation on a single Fourier block. -/
theorem rect_block_cardinal25 {N m : ℕ} [NeZero N] [NeZero m]
    (hm : m ∣ N) (H : ℤ) (τ b : ℂ) (hb : b.im ≠ 0)
    (s : Finset (Multiplicative ((Fin 3 × Fin 3) → ZMod N)))
    (block : ∀ f ∈ s, ∀ g ∈ s, latticePair (rectSubgroup hm H) f =
      latticePair (rectSubgroup hm H) g)
    {i k : Multiplicative ((Fin 3 × Fin 3) → ZMod N)} (hi : i ∈ s) (hk : k ∈ s) :
    let f := latticeNode (fun a : Fin 3 × Fin 3 => sepZ τ b a.1 a.2)
    (∏ j ∈ s.erase i, (f k - f j)) / (∏ j ∈ s.erase i, (f i - f j)) =
      if k = i then 1 else 0 := by
  intro f
  have hq : 0 < N / m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos N) hm) (NeZero.pos m)
  have hn : b ≠ 0 := by
    intro h
    apply hb
    simp [h]
  have hp : 0 < ((N / m : ℕ) : ℝ) * ‖b‖ * min 1 |b.im| :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hq) (norm_pos_iff.mpr hn))
      (lt_min zero_lt_one (abs_pos.mpr hb))
  have hd : (∏ j ∈ s.erase i, (f i - f j)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
    exact norm_pos_iff.mp (hp.trans_le (rect_sep hm H τ b i j (block i hi j hjs) hne))
  by_cases hki : k = i
  · subst k
    rw [if_pos rfl, div_self hd]
  · rw [if_neg hki]
    have hz : (∏ j ∈ s.erase i, (f k - f j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, hk⟩) (sub_self _)
    rw [hz, zero_div]
end Q484.Tensor
