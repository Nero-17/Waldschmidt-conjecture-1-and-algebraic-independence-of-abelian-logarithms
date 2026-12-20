import Q484.HeightFull.ChosenActualTangent
import Q484.HeightFull.ChosenShiftInitial
import Q484.HeightFull.ChosenShiftOrigin
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (u : Fin d → Col I J → K) (z : MarkParam I J → K) (c : I → F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1300000

theorem chosenActualBound (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (i : I) (X₀ Y₀ b : ℕ → K) (jet : HJet X₀ Y₀ b (σ g₂))
    (hx : ‖X₀ 0‖ ≤ (p:ℝ)^3) (hy : ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ a, ‖chosenShiftBase x σ n z i a‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ r, σ (x (directPsiAxis i r)) = ![b 0,X₀ 0,Y₀ 0] r)
    (r : Fin 3) (h : ℕ) :
    ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map
      (chosenActualMap x σ n g₂ u z c) (directPsiShift n g₂ i r)))‖ ≤ (p:ℝ)^6 := by
  let φ := chosenActualMap x σ n g₂ u z c
  let f := chosenShiftJet (φ.comp C) g₂ i
  have hf := chosenShiftHJet (φ.comp C) σ g₂ i (chosenActualMap_C x σ n g₂ u z c)
  have e (s : Fin 3) : f s 0 = ![b 0,X₀ 0,Y₀ 0] s := by
    simp [f,chosenShiftJet,φ,directPsiDeriv,chosenActualMap_X,chosenPowerChart_origin,hstart]
  have eq := hf.uniq jet (e 1) (e 2) (e 0)
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have h1 : 1 ≤ (p:ℝ)^3 := one_le_pow₀ hp1
  have h2 : 1 ≤ (p:ℝ)^6 := one_le_pow₀ hp1
  have a := jet.bound h1 hx hy hb hg
  have he : ∀ l, ‖f r l‖ ≤ ((p:ℝ)^3)^(l+2) := by
    intro l
    have t := eq l
    change f 1 l = _ ∧ f 2 l = _ ∧ f 0 l = _ at t
    fin_cases r <;> norm_num
    · rw [t.2.2]; exact (a l).2.2.trans (pow_le_pow_right₀ h1 (by omega))
    · rw [t.1]; exact (a l).1.trans (pow_le_pow_right₀ h1 (by omega))
    · rw [t.2.1]; exact (a l).2.1
  rw [chosenShiftOrigin φ n g₂ i r h (f r) (chosenShiftBase x σ n z i 0)
    (chosenShiftBase x σ n z i 1) rfl (chosenActualShiftBase x σ n g₂ u z c i 0)
    (chosenActualShiftBase x σ n g₂ u z c i 1)]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (chosenShiftBound p he (hz 0) h).trans (by rw [← pow_mul]; exact le_rfl)
  · split
    · exact (hz 1).trans ((inv_le_one_of_one_le₀ h2).trans h2)
    · simp
#print axioms chosenActualBound
end
end Q484.Signed.Direct
