import Q484.HeightFull.MarkedOrbitLocalInput
import Q484.HeightFull.ChosenTwistSmall
import Q484.HeightFull.ChosenPsiSigmaNorm
namespace Q484.HeightFull
open Q484.Height Q484.HeightDisk Q484.HeightGrid PowerSeries
variable {I A : Type} [LinearOrder I] [AddCommGroup A]
theorem markedOrbitLocalDisk (p : ℕ) [hp : Fact p.Prime]
    (E : WeierstrassCurve ℚ_[p]) (W T : PowerSeries ℚ_[p])
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1)
    (hw : LongWEquation E W)
    (hflow : derivative (X*T) = PowerSeries.subst (X*T) (longField E W))
    (P : I → A) (s d : A → ℚ) (q : A → ℚ_[p])
    (hs : ∀ i, s (P i) ≠ 0)
    (deep : ∀ i, ‖q (P i)‖ ≤ ((p:ℝ)^10)⁻¹)
    (nz : ∀ i, q (P i) ≠ 0) (nz' : ∀ i j, q (P i)+q (P j) ≠ 0)
    (hn : ∀ i, ‖(d (P i) : ℚ_[p])‖ = ‖q (P i)‖)
    (hn' : ∀ i j, ‖(d (P i+P j) : ℚ_[p])‖ = ‖q (P i)+q (P j)‖) :
    let σ := fun z => z * hValue (sigmaSeries (longX W⁻¹ T E.b₂)) z
    let t := fun x => longL E W T (q x) - 1 / (-2 * longShortX E W T (q x) / longShortY E W T (q x))
    ∃ S D : PairIndex I → ℚˣ,
      (∀ j, (S j : ℚ) = orbitSmallS P s j) ∧
      (∀ j, (D j : ℚ) = orbitDRatio P d j) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) ≠ 0) ∧
      (∀ j, orbitΘ P q σ j ≠ 0) ∧
      (∀ j, ‖orbitTq P q t j‖ ≤ twistRadius p) ∧
      (∀ j, ‖((D j : ℚ) : ℚ_[p]) / orbitΘ P q σ j‖ = 1) ∧
      (∀ j, ((S j : ℚ) : ℚ_[p]) * ((D j : ℚ) : ℚ_[p]) =
        ((orbitSmallS P s j * orbitDRatio P d j : ℚ) : ℚ_[p])) := by
  intro σ t
  have hp1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have hq (i : I) : ‖q (P i)‖ ≤ ((p:ℝ)^6)⁻¹ :=
    (deep i).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hp1 (by decide)))
  have sig := chosenPsiSigmaNorm p E W T h1 h2 h3 h4 h6 hw hflow
  refine markedOrbitLocalInput P s d q t σ hs ?_ ?_ ?_ ?_ ?_
  · intro i
    exact Rat.cast_ne_zero.mp (norm_ne_zero_iff.mp ((hn i).trans_ne (norm_ne_zero_iff.mpr (nz i))))
  · intro i j
    exact Rat.cast_ne_zero.mp (norm_ne_zero_iff.mp ((hn' i j).trans_ne (norm_ne_zero_iff.mpr (nz' i j))))
  · exact fun i => (hn i).trans (sig _ (hq i)).symm
  · exact fun i j => (hn' i j).trans (sig _ ((IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hq i) (hq j)))).symm
  · intro i j
    exact twistSmall_mul p _ _ (twistSmall p E W T h1 h2 h3 h4 h6 hw hflow _ (hq i) (nz i) (deep i))
      ((hq j).trans (inv_le_one_of_one_le₀ (one_le_pow₀ hp1)))
#print axioms markedOrbitLocalDisk
end Q484.HeightFull
