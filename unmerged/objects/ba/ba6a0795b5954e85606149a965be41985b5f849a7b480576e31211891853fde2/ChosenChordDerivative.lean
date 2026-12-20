import Q484.HeightFull.ChosenTorusDeriv
import Q484.HeightFull.ChosenChordSum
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

theorem chosenChordDerivative (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (sign : Bool) (i : Fin d) (a t : K) (L : MvPowerSeries (Fin d) K)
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
  intro w E q v D l X₁ hq hs hX hY hB data
  let u := fun r s => chosenPhysicalTangent (σ (n:F)) (Pi.single (e r) 1) (.log (row j) s)
  have hj := jetAtPoint_spec (y (row j)) (σ g₂/2) u
  have hf : jetInvariantAt ![w 1,w 2,w 0] (σ g₂/2) u := by
    have hh : ![w 1,w 2,w 0] = jetAtPoint (y (row j)) (σ g₂/2) u := by
      funext r
      fin_cases r <;> rfl
    rw [hh]
    exact hj.2
  have ho : ∀ r, constantCoeff (w r) = ![b 0,X₀ 0,Y₀ 0] r := by
    intro r
    change constantCoeff (jetAtPoint _ _ u (![2,0,1] r)) = _
    rw [hj.1,hstart]
    fin_cases r <;> rfl
  have hsum := chosenChordSum p σ g₂ w u q hf a t (z (.inr (col j))) L hs X₀ Y₀ b jet
    hx hy hb hg hq ho hne he hX hY hB
  have hd := chosenTorusDeriv x σ n g₂ z row col S y e j p sign i
    (C (z (.inr (col j))) + L) data.1 data.2 hsum
  simpa only [add_sub_cancel_left] using hd
#print axioms chosenChordDerivative
end
end Q484.Signed.Direct
