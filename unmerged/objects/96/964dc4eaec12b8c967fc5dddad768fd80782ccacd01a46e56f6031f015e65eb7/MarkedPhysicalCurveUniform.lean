import Q484.HeightFull.MarkedPhysicalCurveReceive
namespace Q484.HeightFull
open WeierstrassCurve.Affine Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open scoped Classical
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
variable {L I : Type} [Field L] {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    (g₂ g₃ : L)
local notation "ShortModel" => (markedShort g₂ g₃)
theorem markedPhysicalCurveUniform (u t : ∀ i, K i → L)
    {Cp : Type} [NormedField Cp] [IsUltrametricDist Cp] (τ : L →+* Cp) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type) [Field F] [Algebra L F] [CharZero F]
    (σ : F →+* Cp) (compat : ∀ x, σ (algebraMap L F x) = τ x)
    (m N : ℕ) (Q : I → Point ((markedShort g₂ g₃).baseChange F))
    (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F)) (B : I → F) (c : ∀ i, K i → F)
    (good : Good Q P) (hn : ∀ i j, (2:ℕ) • P i j ≠ 0)
    (hu : ∀ i j, markedX (P i j) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (P i j) = algebraMap L F (t i j))
    (hq : ∀ i, ‖σ (markedX (Q i))‖ ≤ (p:ℝ)^12)
    (plus : ∀ i j, ‖σ (markedX (Q i + P i j))‖ ≤ (p:ℝ)^12)
    (minus : ∀ i j, ‖σ (markedX (Q i - P i j))‖ ≤ (p:ℝ)^12),
    ∀ z, markedCurveOutputs (gridPhysical ShortModel m N Q P B c) z → ‖σ z‖ ≤ Real.exp (4*C) := by
  let f := fun j => ‖τ (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t j)‖
  let C := (p:ℝ)^12 + ∑ j, f j
  have hsum : 0 ≤ ∑ j, f j := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hp : 0 ≤ (p:ℝ)^12 := by positivity
  have hc : 0 ≤ C := add_nonneg hp hsum
  have he : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp C)
  refine ⟨C,hc,?_⟩
  intro F _ _ _ σ compat m N Q P B c good hn hu ht hq plus minus
  refine markedPhysicalCurveReceive g₂ g₃ m N Q P B c u t good hn hu ht σ p 0 C hc
    ((le_add_of_nonneg_right hsum).trans he) (by simpa using (Real.exp_pos C).le) ?_
    (by simpa using hq) (by simpa using plus) (by simpa using minus)
  intro j
  rw [compat]
  have hj : f j ≤ ∑ k, f k := Finset.single_le_sum (f := f) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  exact hj.trans ((le_add_of_nonneg_left hp).trans he)
#print axioms markedPhysicalCurveUniform
end Q484.HeightFull
