import Q484.SingleCrystal.ChainSignedWideNodes
import Q484.SingleCrystal.ChainWidePhysical
namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 6500000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor


open Q484.PositiveSection Q484.Crystal Q484.JointCrystal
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
theorem chainWideNodePhysical (hΩ : (twistPeriods Λ η).det = twistTau)
    (periods : FW.Periods) 
    (fw : ∀ i, FW.OneVariable periods (hpPoleMarks E₀ i)) (hadd : ∀ i, FW.Addition periods E₀ i (hpPoleMarks E₀ i))
    (sigma : SigmaPeriods E₀.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E₀.S z = 0 → ∃ k, z = FW.period periods k)
    {G : Type*} [AddCommGroup G] (π : ℂ →+ G) (period : ∀ k, π (FW.period periods k) = 0)
    (free : ∀ i, LinearIndependent ℤ (fun j => π (E₀.q i j)))
    (add : ∀ i j z, E₀.S z ≠ 0 → (E₀.X z - E₀.X (E₀.q i j)) * (E₀.S z * E₀.S (E₀.q i j))^2 =
      -(E₀.S (z + E₀.q i j) * E₀.S (z - E₀.q i j)))
    (g₂ : K) (Y : ∀ i, J₀ i → K) (imag : K)
    (k p v c d₀ : ℕ) (hk : 2 ≤ k) (hp : 2 ≤ p) (hv : 154 ≤ v)
    (hd : 0 < d) (hd₀ : 4 < d₀) (B : ℝ) (hB : 1 ≤ B) (hM : ∀ i j, ‖M₁ i j‖ ≤ B)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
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
    ∀ aux : ℕ,
    let dBox := max (k+75) (b+6)
    let cutoff := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let P₀ := precision 0 m aux
    let M₀ := ⌈P₀ * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M₀+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M₀)
    ∃ (q : ((Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m) → MvPolynomial (Unit × P J₀) K) (bitsQ bad : ℕ) (H : ℝ),
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    bad * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) ∧
    let J := wideJet k m
    let raw := fun u => productJet J (fun x : (Multiplicative (Fin d → ZMod (m^k))) => jetAtPoint (MarkedProjection.denom J₀) W q (point x) u)
    ∀ (χ : (Multiplicative (Fin d → ZMod (m^k))) → (Multiplicative (Fin d → ZMod (m^k))) →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (pick : Fin k → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun a => M a.1) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊), ∃ L E' : Matrix (JetIndex d (wideJet k m) × (Multiplicative (Fin d → ZMod (m^k)))) (JetIndex d (wideJet k m) × (Multiplicative (Fin d → ZMod (m^k)))) ℂ,
        (raw (a,activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by
  intro b
  have hb : v+3 ≤ b := le_max_left _ _
  have ht : max ⌈((d₀+1:ℕ):ℝ)⌉₊ (k+66+2) + 1 ≤ b := by
    rw [Nat.ceil_natCast]
    exact le_max_right _ _
  filter_upwards [hpSignedWideNodes f E₀ Λ η β γ₀ hΩ periods fw hadd sigma period_eq zeros π period free add g₂ Y imag k p v b c ((d₀+1:ℕ):ℝ) hk hp hv hb ht, registerPhysicalBound d hd₀ hB, eventually_ge_atTop 1, smooth_top.eventually (eventually_ge_atTop 2)] with m run bound hm hr
  intro inst F _ _ τ ζ hζ hi h₂ hY ok values Cdel pack C₀ w R Z M W point hpack hpack' hC₀ hreserve hval hgeo aux
  have result := run F τ ζ hζ hi h₂ hY ok values Cdel pack C₀ hpack hpack' hC₀ hreserve hval hgeo
  exact chainWidePhysical (v:=v) (aux:=aux) (c:=c) (C:=Cdel) (pack:=pack) (C₀:=C₀)
    τ ζ imag W M point hd hm hr bound (fun _ => hM) n D₀ d₁ hQ hF result
#print axioms chainWideNodePhysical
end Q484.Height
