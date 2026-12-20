import Q484.HeightFull.ChosenChordDerivative
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal Q484.CrystalFull MvPowerSeries
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    [CompleteSpace K] [IsUltrametricDist K]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (row col : J → I) (S : PowerSeries F)
    (y : I → Fin 3 → K) (e : Fin d ≃ Col I J) (j : J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000

theorem rawPsiChord (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (sign : Bool) (i : Fin d) (a t : K)
    (X₀ Y₀ b : ℕ → K) (jet : HJet X₀ Y₀ b (σ g₂))
    (hx : ‖X₀ 0‖ ≤ (p:ℝ)^3) (hy : ‖Y₀ 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hstart : y (row j) = ![X₀ 0,Y₀ 0,b 0])
    (hne : X₀ 0 ≠ a)
    (he : Y₀ 0^2 - 4*X₀ 0^3 + 2*(σ g₂/2)*X₀ 0 = t^2 - 4*a^3 + 2*(σ g₂/2)*a) :
    let w := chosenPhysicalMoving σ n g₂ y e (row j)
    let E := MvPolynomial.eval₂Hom (C.comp σ) w
    let q := z (.inl (.inl (col j,0)))
    let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e i) 1)
    let L := (w 2 - C t) * (w 1 - C a)⁻¹ * C (2:K)⁻¹
    let D := C (v (.center j)) + L * C (v (.log (row j) 0))
    let l := (Y₀ 0-t)/(2*(X₀ 0-a))
    let X₁ := l^2-X₀ 0-a
    ‖q‖ ≤ ((p:ℝ)^6)⁻¹ →
    2*(w 1 - C a)*L = w 2 - C t →
    jetShift X₀ q 0 = X₁ →
    jetShift Y₀ q 0 = -Y₀ 0 + 2*l*(X₀ 0-X₁) →
    jetShiftB b q 0 0 = b 0 - z (.inr (col j)) - l →
    (‖constantCoeff (chosenPhysicalCenterLog x σ n z row col e j +
      chosenPhysicalH σ g₂ z w (col j))‖ ≤ ((p:ℝ)^2)⁻¹ ∧
      ∀ k, Summable (fun m : ℕ => coeff k (C q ^ (m+1) * E (psiHKernel g₂ m)))) →
    pderiv i (chosenTorusEnd x σ n g₂ z row col S y e j sign) =
      chosenTorusEnd x σ n g₂ z row col S y e j sign * (if sign then D else -D) := by

  intro w E q v L D l X₁ hq hX hY hB data
  have hn : constantCoeff (w 1-C a) ≠ 0 := by
    rw [map_sub,constantCoeff_C]
    have hc : constantCoeff (w 1) = y (row j) 0 := (jetAtPoint_spec (y (row j)) (σ g₂/2)
      (fun r b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e r) 1) (.log (row j) b))).1 0
    rw [hc,hstart]
    exact sub_ne_zero.mpr hne
  have hs : 2*(w 1 - C a)*L = w 2 - C t := by
    have h2 : (2 : MvPowerSeries (Fin d) K) * C (2:K)⁻¹ = 1 := by
      rw [← map_ofNat (C : K →+* MvPowerSeries (Fin d) K) 2,← map_mul,
        mul_inv_cancel₀ (by norm_num),map_one]
    calc
      _ = (w 2-C t) * ((w 1-C a)*(w 1-C a)⁻¹) * (2*C (2:K)⁻¹) := by unfold L; ring
      _ = _ := by rw [MvPowerSeries.mul_inv_cancel _ hn,h2,mul_one,mul_one]
  exact chosenChordDerivative x σ n g₂ z row col S y e j p sign i a t L X₀ Y₀ b jet
    hx hy hb hg hstart hne he hq hs hX hY hB data
#print axioms rawPsiChord
end
end Q484.Signed.Direct
