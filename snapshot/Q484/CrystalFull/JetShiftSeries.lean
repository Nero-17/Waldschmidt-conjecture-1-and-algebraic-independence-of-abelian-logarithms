import Q484.CrystalFull.JetShiftLayer
import Q484.CrystalFull.JetShiftSum

namespace Q484.CrystalFull
variable {σ K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

noncomputable def jetShiftSeries (P : MvPowerSeries σ K) (a b : σ → K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑' m : ℕ, jetShiftLayer P a b (n+m) n

theorem jetShiftSeries_bound (P : MvPowerSeries σ K) (a b : σ → K) {q r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (ha : ∀ i, ‖a i‖ ≤ r) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hP : ∀ d, ‖MvPowerSeries.coeff d P‖ ≤ q*((d.degree:ℝ)+1)) (n : ℕ) :
    HasSum (fun m : ℕ => jetShiftLayer P a b (n+m) n)
      (PowerSeries.coeff n (jetShiftSeries P a b)) ∧
    ‖PowerSeries.coeff n (jetShiftSeries P a b)‖ ≤ q/(1-r)^2 * ((n:ℝ)+1) := by
  have hq : 0 ≤ q := by simpa using (norm_nonneg _).trans (hP 0)
  have aux (m : ℕ) : ‖jetShiftLayer P a b (n+m) n‖ ≤
      q*((n:ℝ)+1)*((m:ℝ)+1)*r^m := by
    have h := jetShiftLayer_bound P a b hr ha hb hP (n+m) n
    rw [if_pos (Nat.le_add_right n m),Nat.add_sub_cancel_left,Nat.cast_add] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [mul_assoc q]
    apply mul_le_mul_of_nonneg_left _ hq
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) m)]
  obtain ⟨hs,hn⟩ := jetShiftSum hr hr' (by positivity : 0 ≤ q*((n:ℝ)+1)) _ aux
  rw [jetShiftSeries,PowerSeries.coeff_mk]
  refine ⟨hs.hasSum,hn.trans ?_⟩
  exact le_of_eq (by ring)

end Q484.CrystalFull
