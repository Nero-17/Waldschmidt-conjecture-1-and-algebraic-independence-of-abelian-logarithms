import Q484.Local.OtherQuotient
import Q484.AddChange.Linear
import Q484.Upper.PolyFamilyMerge
import Q484.MixedSlots.ThreeGridPointCostN6

namespace Q484.ChartPhysical
open Q484.Local Q484.AddChange NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem markedPairCostN7 {x y : F} {H J : ℝ}
    (hx : jointEnvelope (fun a => x = a) H)
    (hy : jointEnvelope (fun a => y = a) J) (s : F) (hs : s = 1 ∨ s = -1) :
    jointEnvelope (fun a => x + s * y = a) (H + J + Real.log 3) := by
  have unit : jointEnvelope (fun a : F => a = 1 ∨ a = -1) 0 := by
    refine ⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ => le_rfl, ?_, ?_, ?_⟩
    · rintro v _ (rfl | rfl) <;> simp [map_neg_eq_map]
    · rintro v _ (rfl | rfl) <;> simp
    · intro t
      simp [coefficientCost]
  refine (jointEnvelope_linear (X := Fin 2) unit (hx.merge hy) 2).mono ?_ (by norm_num)
  rintro _ rfl
  refine ⟨Finset.univ, ![1,s], ![x,y], by simp, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i
    · exact Or.inl rfl
    · exact hs
  · intro i _
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp [Fin.sum_univ_two]

private theorem markedDiffCostN7 {x y : F} {H J : ℝ}
    (hx : jointEnvelope (fun a => x = a) H)
    (hy : jointEnvelope (fun a => y = a) J) :
    jointEnvelope (fun a => x - y = a) (H + J + Real.log 3) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using markedPairCostN7 hx hy (-1) (Or.inr rfl)

theorem threeGridMarkedBetaHeightN7 {A ι : Type} (t : A → ι × Fin 3 → F)
    (B : Fin 3 → F) {H J : ℝ}
    (ht : jointEnvelope (fun a => ∃ y i, t y i = a) H)
    (hb : jointEnvelope (fun a => ∃ j, B j = a) J)
    (y : A) (i : ι) (hne : t y (i,1) ≠ B 1) :
    jointEnvelope (fun a => t y (i,0) + B 0 -
      (t y (i,2) - B 2) / (2 * (t y (i,1) - B 1)) = a)
      (4 * (H + J) + 6 * Real.log 3) := by
  have T (k : Fin 3) : jointEnvelope (fun a => t y (i,k) = a) H :=
    ht.mono (fun _ h => ⟨y,(i,k),h⟩) le_rfl
  have U (k : Fin 3) : jointEnvelope (fun a => B k = a) J :=
    hb.mono (fun _ h => ⟨k,h⟩) le_rfl
  have sum := markedPairCostN7 (T 0) (U 0) 1 (Or.inl rfl)
  simp only [one_mul] at sum
  have dx := markedDiffCostN7 (T 1) (U 1)
  have dy := markedDiffCostN7 (T 2) (U 2)
  have den := markedPairCostN7 dx dx 1 (Or.inl rfl)
  simp only [one_mul, ← two_mul] at den
  have nz : (2:F) * (t y (i,1) - B 1) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne)
  have slope := otherQuotient dy den rfl nz 1
  simp only [pow_one, Nat.cast_one, one_mul] at slope
  have single := slope.mono (smaller := fun a =>
    (t y (i,2) - B 2) / (2 * (t y (i,1) - B 1)) = a)
    (fun _ h => ⟨_, rfl, h⟩) le_rfl
  exact (markedDiffCostN7 sum single).mono (fun _ h => h) (by linarith)

#print axioms threeGridMarkedBetaHeightN7
end Q484.ChartPhysical
