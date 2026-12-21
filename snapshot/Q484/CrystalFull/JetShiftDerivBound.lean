import Q484.CrystalFull.JetShiftLayer

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [Fintype σ]

theorem jetShift_pderiv_bound (P : MvPowerSeries σ K) (i : σ) {q : ℝ}
    (hP : ∀ d, ‖coeff d P‖ ≤ q*((d.degree:ℝ)+1)) (d : σ →₀ ℕ) :
    ‖coeff d (pderiv i P)‖ ≤ 2*q*((d.degree:ℝ)+1) := by
  classical
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hP 0)
  rw [coeff_pderiv,← Nat.cast_succ,norm_mul]
  refine (mul_le_mul (hP _) (IsUltrametricDist.norm_natCast_le_one K _) (norm_nonneg _)
    (by positivity)).trans ?_
  rw [map_add,Finsupp.degree_single,Nat.cast_add,Nat.cast_one,mul_one]
  nlinarith [mul_nonneg hq (Nat.cast_nonneg (α:=ℝ) d.degree)]

theorem jetShiftLayer_pderiv (P : MvPowerSeries σ K) (a b : σ → K) (i : σ) (D n : ℕ) :
    jetShiftLayer (pderiv i P) a b D n =
      ∑ d ∈ jetShiftDegrees σ (D+1), coeff d P * (d i : K) *
        PowerSeries.coeff n (jetShiftMon a b (d - Finsupp.single i 1)) := by
  classical
  let f : (σ →₀ ℕ) ↪ (σ →₀ ℕ) := ⟨fun d => d + Finsupp.single i 1,
    fun _ _ h => add_right_cancel h⟩
  have sub : (jetShiftDegrees σ D).map f ⊆ jetShiftDegrees σ (D+1) := by
    intro d hd
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hd
    change e + Finsupp.single i 1 ∈ jetShiftDegrees σ (D+1)
    rw [mem_jetShiftDegrees,map_add,Finsupp.degree_single,mem_jetShiftDegrees.mp he]
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · rw [Finset.sum_map,jetShiftLayer]
    apply Finset.sum_congr rfl
    intro d _
    have hf : f d = d + Finsupp.single i 1 := rfl
    rw [hf,add_tsub_cancel_right,coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,
      Nat.cast_add,Nat.cast_one]
  · intro d hd hn
    have hz : d i = 0 := by
      by_contra h
      have le : Finsupp.single i 1 ≤ d := by
        intro j
        by_cases hj : j = i
        · subst j
          rw [Finsupp.single_eq_same]
          omega
        · simp [Finsupp.single_eq_of_ne hj]
      have he := tsub_add_cancel_of_le le
      apply hn
      refine Finset.mem_map.mpr ⟨d - Finsupp.single i 1,?_,he⟩
      apply mem_jetShiftDegrees.mpr
      have eq := congrArg Finsupp.degree he
      rw [map_add,Finsupp.degree_single,mem_jetShiftDegrees.mp hd] at eq
      exact Nat.add_right_cancel eq
    simp [hz]

end Q484.CrystalFull
