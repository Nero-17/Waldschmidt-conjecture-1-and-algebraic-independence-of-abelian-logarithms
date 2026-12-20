import Q484.Tensor.SepTail

namespace Q484.Tensor

open Filter Asymptotics Real

/-- One common exceptional set even when the scale, frame, subgroup and
comparison space can be chosen independently at each node. -/
theorem sepAllScaleCount {ι : Type*} (grid : Finset ℤ) (passes : ℤ → ι → Prop)
    [DecidablePred (fun z => ∃ i, passes z i)] (H : ℤ) (R k : ℕ)
    (hH : H + 1 = (2 : ℤ)^k)
    (tail : ∀ z ∈ grid, z ≠ 0 → z ≠ 1 → z ≠ -H-1 → ∀ i, passes z i →
      ∃ a : ℕ, (a : ℤ) ∣ H+1 ∧ ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (R : ℤ)) :
    (grid.filter fun z => ∃ i, passes z i).card ≤ (k+1)*(2*R+1)+3 := by
  let nodes := grid.filter fun z => ∃ i, passes z i
  let special : Finset ℤ := {0, 1, -H-1}
  have hs : special.card ≤ 3 := by
    unfold special
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  have hc : (nodes \ special).card ≤ (k+1)*(2*R+1) := by
    apply sepTailPowCount
    intro z hz
    obtain ⟨hm, hn⟩ := Finset.mem_sdiff.mp hz
    obtain ⟨hg, i, hi⟩ := Finset.mem_filter.mp hm
    simp only [special, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    rw [← hH]
    exact tail z hg hn.1 hn.2.1 hn.2.2 i hi
  have hsub : nodes ⊆ (nodes \ special) ∪ special := by
    intro z hz
    by_cases h : z ∈ special
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz,h⟩)
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add hc hs))

theorem sepAllScaleLittleO {α : Type*} {l : Filter α} {m : α → ℝ}
    (hm : Tendsto m l atTop) (k R count : α → ℕ) (C : ℝ) (hC : 0 < C)
    (hk : ∀ᶠ t in l, (k t : ℝ) + 1 ≤ C * log (m t))
    (hR : ∀ᶠ t in l, (R t : ℝ) ≤ m t ^ (9 / 10 : ℝ))
    (hc : ∀ᶠ t in l, count t ≤ (k t+1)*(2*R t+1)+3) :
    (fun t => (count t : ℝ)) =o[l] m := by
  refine isLittleO_iff.mpr fun ε he => ?_
  filter_upwards [hk, hR, hc, hm.eventually (eventually_ge_atTop 1),
    hm.eventually ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1 / 10 by norm_num)).def
      (show 0 < ε / (6*C) by positivity))] with t ha hb hd h1 hl
  have hp : 0 < m t := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (log_nonneg h1),
    abs_of_pos (by positivity)] at hl
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_pos hp]
  have hx : 1 ≤ m t ^ (9 / 10 : ℝ) := Real.one_le_rpow h1 (by norm_num)
  have hn : (count t : ℝ) ≤ ((k t : ℝ)+1)*(2*(R t : ℝ)+1)+3 := by exact_mod_cast hd
  calc
    _ ≤ ((k t : ℝ)+1)*(6*m t ^ (9 / 10 : ℝ)) := by
      have : 3 ≤ ((k t : ℝ)+1)*3 := by linarith [(Nat.cast_nonneg (α := ℝ) (k t))]
      linarith [mul_le_mul_of_nonneg_left
        (show 2*(R t : ℝ)+1+3 ≤ 6*m t ^ (9 / 10 : ℝ) by linarith)
        (show 0 ≤ (k t : ℝ)+1 by positivity)]
    _ ≤ (C * (ε / (6*C) * m t ^ (1 / 10 : ℝ))) * (6*m t ^ (9 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_right (ha.trans (mul_le_mul_of_nonneg_left hl hC.le)) (by positivity)
    _ = ε * m t := by
      have hh : m t ^ (1 / 10 : ℝ) * m t ^ (9 / 10 : ℝ) = m t := by
        rw [← Real.rpow_add hp]; norm_num
      field_simp
      <;> nlinarith [congrArg (fun x => ε * x) hh]



/-- The paper parameters with binary logarithms, along any sequence of levels. -/
theorem sepAllScale {ι α : Type*} {l : Filter α} {m : α → ℝ}
    (hm : Tendsto m l atTop) (grid : α → Finset ℤ) (passes : α → ℤ → ι → Prop)
    [∀ t, DecidablePred (fun z => ∃ i, passes t z i)]
    (tail : ∀ᶠ t in l, ∀ z ∈ grid t, z ≠ 0 → z ≠ 1 →
      z ≠ -((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊) →
      ∀ i, passes t z i → ∃ a : ℕ, (a : ℤ) ∣ (2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ ∧
        ∃ v : ℤ, z = (a : ℤ)*v ∧ |v| ≤ (⌊m t ^ (9 / 10 : ℝ)⌋₊ : ℤ)) :
    (fun t => ((grid t).filter fun z => ∃ i, passes t z i).card : α → ℝ) =o[l] m := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  refine sepAllScaleLittleO hm (fun t => ⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊)
    (fun t => ⌊m t ^ (9 / 10 : ℝ)⌋₊)
    (fun t => ((grid t).filter fun z => ∃ i, passes t z i).card)
    (2 / log 2) (by positivity) ?_ ?_ ?_
  · filter_upwards [hm.eventually (eventually_ge_atTop 2)] with t ht
    have hlog := log_le_log (by norm_num : (0:ℝ) < 2) ht
    have h0 : 0 < log (m t) := hp.trans_le hlog
    refine (add_le_add_left (Nat.floor_le
      (show 0 ≤ (19/20 : ℝ) * (log (m t) / log 2) by positivity)) 1).trans ?_
    field_simp
    <;> linarith
  · filter_upwards [hm.eventually (eventually_ge_atTop 1)] with t ht
    exact Nat.floor_le (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [tail] with t ht
    apply sepAllScaleCount (grid t) (passes t)
      ((2 : ℤ)^⌊(19/20 : ℝ) * (log (m t) / log 2)⌋₊ - 1) _ _ (by ring)
    simpa only [neg_sub, sub_add_cancel, show ∀ x : ℤ, 1-x-1 = -x by intro x; ring] using ht

#print axioms sepAllScale
end Q484.Tensor
