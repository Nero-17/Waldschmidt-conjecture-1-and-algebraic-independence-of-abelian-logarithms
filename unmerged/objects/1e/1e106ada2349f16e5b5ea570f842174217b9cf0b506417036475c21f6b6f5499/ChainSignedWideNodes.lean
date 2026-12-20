import Q484.SingleCrystal.ChainSignedWideDyadicMarked
import Q484.JointCrystal.ManyNodeFrameAxes
import Q484.SingleCrystal.ChainSignedWideDyadicActual
import Q484.HeightComplex.DyadicActual
import Q484.HeightComplex.PoleAxes
import Q484.HeightComplex.PoleMarks
import Q484.HeightComplex.ChartPhysical

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.Crystal Q484.JointCrystal
variable {I K : Type} [Fintype I] [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] [Field K] [NumberField K] {d : ℕ}
    [∀ i, Fintype (Labels (upperMarks (I := I)) i)]
    (f : Col I (PairIndex I) ≃ Fin d)
    (E₀ : EllipticChart (Labels (upperMarks (I := I))))
    (Λ η : ℤ × ℤ →+ ℂ) (β : I → Fin 2 → ℂ) (γ₀ : PairIndex I → ℂ)
set_option quotPrecheck false
local notation "J₀" => Labels (upperMarks (I := I))
local notation "e" => ((modeColumns I).trans f)
local notation "s" => (columnFlip ∘ f.symm)
local notation "M₁" => (manyNodeFrameBasis f (twistPeriods Λ η) β γ₀ (manyNodeFrameCross (fun i j => E₀.ζ (E₀.q i j)) E₀.q))
theorem hpSignedWideNodes (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v b c : ℕ) (T : ℝ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hb : v+3 ≤ b) (ht : max ⌈T⌉₊ (k+66+2) + 1 ≤ b) :
    ∀ᶠ m : ℕ in atTop, ∀ [NeZero (m^k)] (F : Type) [Field F] [Algebra K F]
    (τ : F →+* ℂ) (ζ : F), τ ζ = ZMod.stdAddChar (1 : ZMod (m^k)) →
    τ (algebraMap K F imag) = Complex.I → τ (algebraMap K F g₂) = E₀.g₂ →
    (∀ i j, τ (algebraMap K F (Y i j)) = E₀.Y (E₀.q i j)) →
    ∀ (ok : Multiplicative (Fin d → ZMod (m^k)) → Prop)
    (values : Multiplicative (Fin d → ZMod (m^k)) → Values (F := F) J₀)
    (Cdel pack C₀ : ℝ),
    let w := b+7
    let R := smoothR m

    let Z := periodForms e (fullPeriods f (twistPeriods Λ η) β γ₀) s
    let M := fun _ : Fin k => M₁
    let W := fun i => frameW g₂ Y (Q484.JointCrystal.signedFrame (L := K) e s i)
    let point := fun x => MarkedProjection.point (ok x) (values x)
    (m:ℝ) ≤ pack → pack * R^(w+v+50) ≤ (m:ℝ)^2 → ((w+v+50:ℕ):ℝ) ≤ C₀ →
    1 + 2 * ((c+2 : ℕ) : ℝ) ≤ Cdel*R →
    (∀ x, ok x → GridValues τ (values x) Z E₀
      (fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ))) →
    (∀ x, (∀ i, ∀ u ∈ hpPoleMarks E₀ i, ∀ t, Z.z i (hpComplexCenter x) - u ≠ FW.period periods t) → ok x) →
    WideDyadicOutput τ ζ imag W M point w c T Cdel pack C₀ := by
  exact hpSignedWideDyadicMarked E₀ e Λ η (pureExtend β) (centerExtend γ₀) s hΩ M₁
    (manyNodeFrameAxes f (twistPeriods Λ η) β γ₀ (fun i j => E₀.ζ (E₀.q i j)) E₀.q hΩ)
    periods fw hadd sigma period_eq zeros π period free add g₂ Y imag k p v b c T hk hp hv hb ht
#print axioms hpSignedWideNodes
end Q484.Height
