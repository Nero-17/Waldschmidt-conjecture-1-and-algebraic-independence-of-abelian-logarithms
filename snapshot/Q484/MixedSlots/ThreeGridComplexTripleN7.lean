import Q484.MixedSlots.ThreeShiftComplexOutsideN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal
open scoped PeriodPair

theorem threeGridComplexTripleN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (ker : ∀ z, q z = 0 ↔ z ∈ L.lattice) (K : Set ℂ) (hK : IsCompact K)
    (B : ℝ) (hb : 0 ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ a y : E, (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ z ∈ K, q z = y-a → ∀ w : ℂ, ‖w‖ ≤ B → ∀ j : Fin 3,
      ‖(![w-tracePeriodZeta L z, ℘[L] z, ℘'[L] z] : Fin 3 → ℂ) j‖ ≤
        C / (δ/(3*N))^3 := by
  obtain ⟨c,hc,h⟩ := threeShiftComplexOutside_expN7 L q ker K hK
  refine ⟨1+B+c, by linarith, ?_⟩
  intro N hn δ hd h1 a y miss z hz he w hw j
  obtain ⟨t,x,y'⟩ := h N hn δ hd h1 a y miss z hz he
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  let r := δ/(3*N)
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h3 : r^3 ≤ r^2 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hu (sq_nonneg r)
  have h2 : r^2 ≤ r := by simpa [pow_two] using mul_le_mul_of_nonneg_left hu hr.le
  have hB : B ≤ B/r^3 := (le_div_iff₀ (by positivity)).mpr
    (by simpa using mul_le_mul_of_nonneg_left (h3.trans (h2.trans hu)) hb)
  have big : c/r^3 ≤ (1+B+c)/r^3 :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  fin_cases j
  · change ‖w-tracePeriodZeta L z‖ ≤ (1+B+c)/r^3
    refine (norm_sub_le _ _).trans ((add_le_add (hw.trans hB)
      (t.trans (div_le_div_of_nonneg_left hc (by positivity) (h3.trans h2)))).trans ?_)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · exact x.trans ((div_le_div_of_nonneg_left hc (by positivity) h3).trans big)
  · exact y'.trans big

#print axioms threeGridComplexTripleN7
end Q484.MixedSlots
