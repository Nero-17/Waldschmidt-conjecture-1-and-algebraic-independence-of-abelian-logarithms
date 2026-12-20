import Q484.HeightFull.ChosenChordInvariant
import Q484.HeightFull.ChosenSlopeSum
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull Q484.HeightDisk MvPolynomial
noncomputable section
variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem chosenChordSum (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (g₂ : F) (w : Fin 3 → MvPowerSeries (Fin d) K)
    (u : Fin d → Fin 2 → K) (q : K)
    (hf : jetInvariantAt ![w 1,w 2,w 0] (σ g₂ / 2) u)
    (a t χ : K) (L : MvPowerSeries (Fin d) K)
    (hs : 2*(w 1 - MvPowerSeries.C a)*L = w 2 - MvPowerSeries.C t)
    (x y b : ℕ → K) (jet : HJet x y b (σ g₂))
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ r, MvPowerSeries.constantCoeff (w r) = ![b 0,x 0,y 0] r)
    (hne : x 0 ≠ a)
    (he : y 0^2 - 4*x 0^3 + 2*(σ g₂/2)*x 0 = t^2 - 4*a^3 + 2*(σ g₂/2)*a) :
    let l := (y 0-t)/(2*(x 0-a))
    let X₁ := l^2-x 0-a
    jetShift x q 0 = X₁ →
    jetShift y q 0 = -y 0 + 2*l*(x 0-X₁) →
    jetShiftB b q 0 0 = b 0 - χ - l →
    ∀ k, HasSum (fun m : ℕ => MvPowerSeries.coeff k (MvPowerSeries.C q^(m+1) *
      -(MvPowerSeries.C (((m+1).factorial : K)⁻¹) *
      eval₂Hom (MvPowerSeries.C.comp σ) w ((hjetField (psiHZ g₂) 0)^[m] (X 1)))))
      (MvPowerSeries.coeff k (MvPowerSeries.C χ + L)) := by
  intro l X₁ hX hY hB
  have hx₀ : MvPowerSeries.constantCoeff (w 1) = x 0 := hstart 1
  have hy₀ : MvPowerSeries.constantCoeff (w 2) = y 0 := hstart 2
  have hb₀ : MvPowerSeries.constantCoeff (w 0) = b 0 := hstart 0
  have ha : MvPowerSeries.constantCoeff (w 1) ≠ a := hx₀ ▸ hne
  have hi := chosenChordInvariant w a χ L t (σ g₂/2) u hf ha hs (by rw [hx₀,hy₀]; exact he)
  have ho := chosenChordOrigin w a χ L t ha hs
  simp only [hx₀,hy₀,hb₀] at ho
  have endpt : ∀ r, MvPowerSeries.constantCoeff (chosenChord w a χ L r) =
      ![jetShiftB b q 0 0,jetShift x q 0,jetShift y q 0] r := by
    intro r
    rw [hX,hY,hB,sub_sub]
    exact congrFun ho r
  have H := chosenSlopeSum p σ g₂ w (chosenChord w a χ L) u q hf hi x y b jet hx hy hb hg hq hstart endpt
  have eq : w 0 - chosenChord w a χ L 0 = MvPowerSeries.C χ + L := sub_sub_cancel _ _
  rw [eq] at H
  exact H
#print axioms chosenChordSum
end
end Q484.Signed.Direct
