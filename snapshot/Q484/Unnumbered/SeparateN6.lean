import Mathlib

namespace Q484.Unnumbered

theorem separateN6 {I Y : Type} [Fintype I] [Nonempty Y] (f : Y → I → ℝ)
    (hc : ∀ u v (t : ℝ), 0 ≤ t → t ≤ 1 →
      ∃ w, ∀ i, f w i ≤ (1-t)*f u i + t*f v i)
    (hw : ∀ p : I → ℝ, (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      ∃ y, ∑ i, p i * f y i ≤ 0) :
    ∀ ε : ℝ, 0 < ε → ∃ y, ∀ i, f y i ≤ ε := by
  classical
  intro ε hε
  let C : Set (I → ℝ) := {x | ∃ y, ∀ i, f y i < x i}
  have ho : IsOpen C := by
    have he : C = ⋃ y, ⋂ i, {x : I → ℝ | f y i < x i} := by
      ext x
      simp [C]
    rw [he]
    exact isOpen_iUnion fun y => isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (continuous_apply i)
  have hv : Convex ℝ C := by
    rintro x ⟨u, hu⟩ z ⟨v, hv⟩ a b ha hb hab
    obtain ⟨w, hw'⟩ := hc u v b hb (by linarith)
    refine ⟨w, fun i => (hw' i).trans_lt ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, show 1-b=a by linarith]
    rcases ha.eq_or_lt with h | h
    · have hb' : b = 1 := by linarith
      simpa [← h, hb'] using hv i
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu i) h)
      (mul_le_mul_of_nonneg_left (hv i).le hb)
  let c : I → ℝ := fun _ => ε
  by_cases hm : c ∈ C
  · obtain ⟨y, hy⟩ := hm
    exact ⟨y, fun i => (hy i).le⟩
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hv ho hm
  have hpos (y : Y) : 0 < L (f y) := by
    have h := hL (f y + c) ⟨y, fun i => lt_add_of_pos_right _ hε⟩
    rw [map_add] at h
    linarith
  let e : I → I → ℝ := fun i j => if i = j then 1 else 0
  have hexp (x : I → ℝ) : L x = ∑ i, L (e i) * x i := by
    have he : ∑ i, x i • e i = x := by
      ext j
      simp [Finset.sum_apply, e]
    calc
      L x = L (∑ i, x i • e i) := congrArg L he.symm
      _ = _ := by simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨u⟩ := ‹Nonempty Y›
  have hn (i : I) : 0 ≤ L (e i) := by
    by_contra! h
    let t := L (f u) / (-L (e i))
    have ht : 0 < t := div_pos (hpos u) (neg_pos.mpr h)
    have hmem : f u + c + t • e i ∈ C := by
      refine ⟨u, fun j => ?_⟩
      have he : 0 ≤ e i j := by unfold e; split <;> norm_num
      exact (lt_add_of_pos_right (f u j) hε).trans_le
        (le_add_of_nonneg_right (mul_nonneg ht.le he))
    have hh := hL _ hmem
    rw [map_add, map_add, map_smul, smul_eq_mul] at hh
    have ht' : t * (-L (e i)) = L (f u) := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr h))
    linarith
  have hs : 0 < ∑ i, L (e i) := by
    by_contra! h
    have hz (i : I) : L (e i) = 0 :=
      le_antisymm ((Finset.single_le_sum (f := fun j => L (e j))
        (fun j _ => hn j) (Finset.mem_univ i)).trans h) (hn i)
    have h' := hpos u
    rw [hexp] at h'
    simp [hz] at h'
  obtain ⟨y, hy⟩ := hw (fun i => L (e i) / ∑ j, L (e j))
    (fun i => div_nonneg (hn i) hs.le) (by rw [← Finset.sum_div, div_self hs.ne'])
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, ← hexp] at hy
  exact False.elim ((not_lt.mpr hy) (div_pos (hpos y) hs))

end Q484.Unnumbered

#print axioms Q484.Unnumbered.separateN6
