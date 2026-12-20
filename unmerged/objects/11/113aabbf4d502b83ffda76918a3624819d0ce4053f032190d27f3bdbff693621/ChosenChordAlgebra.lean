import Q484.CrystalFull.JetAtPoint
namespace Q484.Signed.Direct
open MvPowerSeries Q484.CrystalFull
noncomputable section
set_option maxHeartbeats 2000000

theorem chosenChordRelation {R : Type} [CommRing R] [IsDomain R] [CharZero R]
    (x y a b c L : R) (hne : x ≠ a)
    (hs : 2*(x-a)*L = y-b)
    (he : y^2 - 4*x^3 + 2*c*x = b^2 - 4*a^3 + 2*c*a) :
    2*L*y = 2*(x^2+x*a+a^2) - c + 2*L^2*(x-a) := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  apply mul_left_cancel₀ (show (2:R) ≠ 0 from by norm_num)
  linear_combination (y+b-2*(x-a)*L)*hs + he

variable {K : Type} [NormedField K] [CharZero K] {d : ℕ}
theorem chosenChordConstant (f : MvPowerSeries (Fin d) K)
    (h : ∀ j, pderiv j f = 0) : f = C (constantCoeff f) := by
  apply MvPowerSeries.ext
  intro m
  by_cases hm : m = 0
  · subst m
    simp
  have hex : ∃ i, m i ≠ 0 := by
    by_contra! hn
    exact hm (Finsupp.ext hn)
  obtain ⟨i,hi⟩ := hex
  have hle : Finsupp.single i 1 ≤ m := by
    intro j
    by_cases hj : i = j
    · subst j
      simp [Nat.one_le_iff_ne_zero.mpr hi]
    simp [Finsupp.single_apply,hj]
  have hh := congrArg (coeff (m-Finsupp.single i 1)) (h i)
  rw [coeff_pderiv,tsub_add_cancel_of_le hle,map_zero] at hh
  rw [coeff_C,if_neg (by simpa [eq_comm] using hm)]
  have nz : (((m-Finsupp.single i 1 : Fin d →₀ ℕ) i : K)+1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero ((m-Finsupp.single i 1 : Fin d →₀ ℕ) i)
  first | exact (mul_eq_zero.mp hh).resolve_left nz | exact (mul_eq_zero.mp hh).resolve_right nz
#print axioms chosenChordRelation
#print axioms chosenChordConstant
end
end Q484.Signed.Direct


