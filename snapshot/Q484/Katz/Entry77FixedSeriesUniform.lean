import Q484.Katz.Entry77FixedSeries
import Q484.Katz.Entry77JetPoint

namespace Q484.Katz
open Q484.Height.MarkedProjection Q484.HeightFull MvPowerSeries
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [Field L] {d : ℕ}
set_option maxHeartbeats 2400000
set_option Elab.async false

private theorem entry77ScalarBound (a : K) (w : Fin d → K) {B : ℝ} (hb : 1 ≤ B)
    (ha : ‖a‖ ≤ B) (hw : ∀ j, ‖w j‖ ≤ B) (m : Fin d →₀ ℕ) :
    ‖coeff m (C a + ∑ j, C (w j) * X j)‖ ≤ B := by
  rw [map_add,map_sum]
  apply (IsUltrametricDist.norm_add_le_max _ _).trans
  refine max_le ?_ ?_
  · rw [coeff_C]
    split <;> simp [ha,zero_le_one.trans hb]
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zero_le_one.trans hb)
    intro j _
    rw [coeff_C_mul,coeff_X]
    split <;> simp [hw,zero_le_one.trans hb]

theorem entry77FixedSeriesUniform (φ : L →+* K) (g₂ : Entry77Axes → L)
    (a : Fin d → Frame Entry77Labels L) {A : ℝ} (ha : 1 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [Algebra L F] (σ : F →+* K)
      (v : Values (F:=F) Entry77Labels), (∀ x, σ (algebraMap L F x) = φ x) →
      ‖σ v.X‖ ≤ A → (∀ i, ‖σ (v.W (none,i))‖ ≤ A) →
      (∀ i, ‖σ (v.W' (none,i))‖ ≤ A) → (∀ i, ‖σ (v.B (none,i))‖ ≤ A) →
      ∀ i (m : Fin d →₀ ℕ), ‖coeff m (entry77FixedPoint (entry77JetSeries σ v g₂ a) i)‖ ≤
        (2:ℝ)^(C*((m.degree:ℝ)+1)) := by
  let c := fun i : Fin 2 => φ (g₂ (none,i))/2
  let ξ := fun (i : Fin 2) (j : Fin d) => ![φ ((a j).z (none,i)),φ ((a j).t (none,i))]
  obtain ⟨C₀,hC₀,run⟩ := entry77FixedSeries c ξ ha
  obtain ⟨B,hB⟩ := (Set.finite_range (fun j => ‖φ (a j).scalar‖)).bddAbove
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max A B) (by norm_num : (1:ℝ)<2)
  refine ⟨max C₀ (n:ℝ),hC₀.trans (le_max_left _ _),?_⟩
  intro F _ _ σ v compat hx hw hw' hb i m
  have hmain : max A B ≤ (2:ℝ)^(max C₀ (n:ℝ)*((m.degree:ℝ)+1)) := by
    refine hn.le.trans ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((le_max_right _ _).trans (le_mul_of_one_le_right (by positivity) (by simp)))
  rcases i with _|(_|⟨i,r⟩)
  · change ‖coeff m (1 : MvPowerSeries (Fin d) K)‖ ≤ _
    rw [coeff_one]
    split
    · rw [norm_one]; exact ha.trans ((le_max_left _ _).trans hmain)
    · rw [norm_zero]; positivity
  · change ‖coeff m (C (σ v.X) + ∑ j, C (σ (algebraMap L F (a j).scalar)) * X j)‖ ≤ _
    refine (entry77ScalarBound _ _ (ha.trans (le_max_left _ _))
      (hx.trans (le_max_left _ _)) ?_ m).trans hmain
    intro j
    rw [compat]
    exact (hB (Set.mem_range_self j)).trans (le_max_right _ _)
  · let z := fun i : Fin 2 × Fin 3 =>
      ![σ (v.W (none,i.1)),σ (v.W' (none,i.1)),σ (v.B (none,i.1))] i.2
    have hz : ∀ i, ‖z i‖ ≤ A := by
      rintro ⟨j,l⟩
      fin_cases l
      · exact hw j
      · exact hw' j
      · exact hb j
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (mul_le_mul_of_nonneg_right (le_max_left C₀ (n:ℝ)) (by positivity)))
    change ‖coeff m (entry77JetAxes σ v g₂ a (none,i) (entry77JetOrder r))‖ ≤ _
    unfold entry77JetAxes
    simp only [compat]
    exact run z hz (i,entry77JetOrder r) m

#print axioms entry77FixedSeriesUniform
end Q484.Katz
