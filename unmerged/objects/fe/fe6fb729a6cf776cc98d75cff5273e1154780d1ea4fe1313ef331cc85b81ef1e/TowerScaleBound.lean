import Q484.MixedFull.TrueTowerCosts
import Q484.Scales.Paper
namespace Q484.QuantTheta
open Q484.Mixed Q484.Local Q484.Main Q484.Smooth Q484.Scales Q484.Readout Q484.General
open Q484.Geometry Q484.CompareFull Q484.ReceivingFull Q484.Division Q484.Spread Q484.PositiveSection Q484.ChartPhysical
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

def towerLargeExponent (d₀ w : ℕ) : ℕ :=
  max (max (d₀+w+55) (d₀+w+55+w+d₀+60)) (max w 110) + 3

def towerScaleBound (ρ : Type) [Fintype ρ] (dim l b d₀ w r count m : ℕ) (G Htor u : ℝ) : Prop :=
    let R := smoothR m
    let J := jetOrder m
    let d := ⌊(m:ℝ)*R^(d₀+3)⌋₊
    let H₀ := 2*((m:ℝ)*R^(d₀+3))
    let U := (r:ℝ)*m
    let V := (m:ℝ)
    let aMax := (m:ℝ)*R^(towerLargeExponent d₀ w)
    let n := ⌈R^31⌉₊^2
    ∀ (B₀ B G₁ x recvHeight a₀ : ℝ),
    0 ≤ B₀ → B₀ ≤ R^w → 0 ≤ B → B ≤ R^w → 0 ≤ G₁ → G₁ ≤ R^w →
    x ≤ (m:ℝ)*R^w → recvHeight ≤ (m:ℝ)*R^w → 0 ≤ a₀ → a₀ ≤ R^w →
    let H := trueVectorCost ρ dim l J d b H₀ G B₀
    let deg := d+J*b
    let L := Real.log (Fintype.card (JetIndex l (J+1)) : ℝ) +
      (max 0 (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H₀ G) +
        B * (deg:ℝ) + Real.log (((deg:ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin dim) × ρ))) +
        J * Real.log (max 1 (m:ℝ)))
    let reg := (zeroWordHeight (Unit ⊕ (Option (Fin dim) × ρ)) l J d b H₀ G + H₀) +
      G₁ * deg + Real.log (J.factorial : ℝ) + L
    let card := (Fintype.card (JetIndex l (J+1)) : ℝ)
    let Hfirst := H + (Real.log (J.factorial : ℝ) + J * Real.log (max 1 (m : ℝ))) + Real.log (card+1)
    let torus := U * Htor + Real.log (J.factorial : ℝ) + J * Real.log (max 1 V)
    let height := Hfirst + torus + Real.log (card+1)
    let Hbudget := (reg + torus + Real.log card) / Real.log 2
    let B' := ⌈(x + n * height) / Real.log 2⌉₊
    let A' := (2*(count:ℝ)+2)*((n:ℝ)+count+1)
    0 ≤ height ∧
    (L + (U*a₀ + J * Real.log (max 1 V)) + Real.log card) / Real.log 2 ≤ aMax ∧
    ((B':ℝ) + (Hbudget+recvHeight) + count*(n:ℝ)^2 + A') * Real.log 2 ≤ (m:ℝ)*R^u*Real.log 2 ∧
    max (B':ℝ) (recvHeight+count*(n:ℝ)^2) ≤ (m:ℝ)*R^u ∧
    aMax + A' ≤ (m:ℝ)*R^u

end Q484.QuantTheta
