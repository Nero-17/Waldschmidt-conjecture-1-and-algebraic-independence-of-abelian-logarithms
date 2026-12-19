import Q484.Unnumbered.AppBSecondN6

namespace Q484.Unnumbered
open Filter Asymptotics
open scoped Classical

/-- Entrywise output of the compression step before pricing the discarded paths.
The count is unsigned, even if several settings use the same pins. -/
def CompressedPathsN6 (E : ℕ) (X err F W : ℝ) : Prop :=
  ∃ (n : ℕ) (j : Fin n → ℤ) (c : Fin n → ℤ) (paths : Fin n → ℕ),
    (∀ i, (c i).natAbs ≤ paths i) ∧
    ((∑ i, paths i : ℕ) : ℝ) ≤ (2:ℝ)^(X + err) ∧
    F = (∑ i, if -(30*(E:ℤ)) ≤ j i ∧ j i < 20*(E:ℤ) then (2:ℝ)^(j i) * c i else 0) ∧
    ∃ a : ℤ, |(∑ i, (2:ℝ)^(j i) * c i) - W - (2:ℝ)^(20*E) * a| ≤ 1/(2:ℝ)^(20*E)

theorem appBPriceTailN6 {ι : Type} {l : Filter ι} (E : ι → ℕ) (U : ι → Type*)
    (F W : ∀ i, U i → Matrix (Fin (2^(E i))) (Fin (2^(E i))) ℝ)
    (width X err : ι → ℝ) (little : err =o[l] X)
    (price : ∀ᶠ i in l, width i < (E i : ℝ)/100 ∧ width i / 512 < X i ∧ X i ≤ width i / 256)
    (data : ∀ᶠ i in l, ∀ u : U i, ∀ x y,
      CompressedPathsN6 (E i) (X i) (err i) (F i u x y) (W i u x y)) :
    ∀ᶠ i in l, ∀ u : U i, ∀ x y, CompressedEntryN6 (E i) (F i u x y) (W i u x y) := by
  filter_upwards [price, data, little.bound (show (0:ℝ) < 1 by norm_num)] with i hp hd he
  obtain ⟨hw,hl,hu⟩ := hp
  have hX : 0 < X i := by linarith
  have hE : 0 < E i := by
    exact_mod_cast (show (0:ℝ) < E i by linarith)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hX, one_mul] at he
  have hprice : (2:ℝ)^(X i + err i) ≤ (2:ℝ)^(9*E i) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith [le_abs_self (err i)]
  intro u x y
  obtain ⟨n,j,c,paths,hs,count,keep,compress⟩ := hd u x y
  refine ⟨hE,n,j,c,?_,keep,compress⟩
  refine le_trans ?_ (count.trans hprice)
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro k _
  have hk : |c k| ≤ (paths k : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hs k
  exact_mod_cast hk

#print axioms appBPriceTailN6
end Q484.Unnumbered
