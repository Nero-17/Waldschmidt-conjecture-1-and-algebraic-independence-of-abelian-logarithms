import Q484.JointCrystal.PairRealSingleMassN7
import Q484.JointCrystal.ManyPairShiftJet
namespace Q484.JointCrystal
open Q484.Height Q484.PositiveSection Q484.MovingCompare Q484.Local
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor
variable {I K F : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] {d n m : ℕ} [NeZero (m^(2*n))]
local notation "G" => Multiplicative (Fin d → ZMod (m^(2*n)))
local notation "A₀" => JetIndex d ((wideJet (2*n) m)) × G
local notation "R₀" => Fin (2*n) × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin (2*n) × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m

theorem pairRealSingleCompleteN7 (σ : F →ₐ[ℚ] ℂ) (slot : R₀) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (V : Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    {aux d₀ v c : ℕ} {C pack C₀ B : ℝ} (hd : 0 < d) (hm : 1 ≤ m)
    (hr : 2 ≤ smoothR m) (bound : RegisterBound d d₀ m B)
    (hM : ∀ i j, ‖V i j‖ ≤ B)
    (height : ℕ) :
    let τ := σ.toRingHom
    let M := fun _ : Fin (2*n) => V
    let R := smoothR m
    let b := max (v+3) (max (d₀+1) ((2*n)+66+2) + 1)
    let dBox := max ((2*n)+75) (b+6)
    let cutoff := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let P₀ := precision 0 m aux
    let M₀ := ⌈P₀ * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((1+1) * (1+1+2) + 2) * (M₀+1)
    let B₀ := Real.exp (((↑(1+1 : ℕ) : ℝ) * (3 + Real.log 1) + 2) * M₀)
    let T := P₀ * R ^ ((dBox+1:ℕ):ℝ)
    50 ≤ R → 1 ≤ T → (Fintype.card (Unit × P J₀) : ℝ) ≤ R →
    T * R^2 * (1 + (⌈R^2⌉₊ : ℝ) * Real.log 2) ≤ height * Real.log 2 →
    WideDyadicOutput τ ζ imag W M point (b+7) c ((d₀+1:ℕ):ℝ) C pack C₀ →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (bitsQ bad : ℕ) (H : ℝ),
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (0 * P₀) + 2) ∧
    (∀ u, (∑ j ∈ (q u).support, ‖σ (algebraMap K F ((q u).coeff j))‖) *
      ((2:ℝ)^⌈R^2⌉₊)^deg ≤ (2:ℝ)^height) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    bad * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card G ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) ∧
    (∃ (e : ℕ) (Gcost : ℝ), 0 ≤ Gcost ∧
      ∀ (exponent : ℕ) (A Bcoord Hcoord : ℝ),
      σ (algebraMap K F imag) = Complex.I → 0 ≤ A →
      ChainShiftJetGeometry c R A Bcoord Hcoord
        (fun y : Fin d → ZMod (m^(2*n)) => fun j : Unit × P J₀ =>
          point (.ofAdd y) j.1 j.2 / point (.ofAdd y) j.1 (MarkedProjection.denom J₀ j.1)) →
      let priceQ := Real.log (max 1 (B₀ * Real.exp (0 * P₀) + 2)) + (m:ℝ)*R^(b+7)
      let priceM := zeroWordHeight (Unit × P J₀) d (wideJet (2*n) m) deg e priceQ Gcost
      let Djet := deg + wideJet (2*n) m * e
      let Ljet := Real.log (((Djet:ℝ)+1)^Fintype.card (Unit × P J₀))
      let row := priceM + Hcoord*Djet + Ljet
      let cap := (max 0 priceM + A*Djet + Ljet) / Real.log 2
      let budget := (priceM + (Bcoord+A)*Djet + Ljet) / Real.log 2
      ∀ bits : ℕ, 0 ≤ row →
      ballThreshold F + (⌈R^31⌉₊^2:ℕ)*row ≤ bits * Real.log 2 →
      cap ≤ m*R^(exponent+72) → (bits:ℝ) ≤ m*R^(exponent+72) →
      budget ≤ m*R^(exponent+72) →
      Nonempty (CurveShiftInput (I:=Fin d → ZMod (m^(2*n))) (D:=JetIndex d (wideJet (2*n) m))
        m exponent c R (fun u : U => productJet (wideJet (2*n) m) (fun y : G =>
          jetAtPoint (MarkedProjection.denom J₀) W (fun t : U => q t.2) (point y) u)))) ∧
    let J := wideJet (2*n) m
    let raw := fun u : U => productJet J (fun x : G => jetAtPoint (MarkedProjection.denom J₀) W (fun t : U => q t.2) (point x) u)
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin (2*n) × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (pick : Fin (2*n) → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (z : Fin (2*n) → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun a => M a.1) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : R₀, ∃ L E' : Matrix A₀ A₀ ℂ,
        (raw (a,activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by
  intro τ M R b dBox cutoff P₀ M₀ deg B₀ T hr50 ht hv budget run
  obtain ⟨q,bitsQ,bad,H,hdq,hcoeff,mass,hden,hsize,hbad,hH,hH',finish⟩ :=
    pairRealSingleMassN7 (aux:=aux) (d₀:=d₀) (v:=v) (c:=c) (C:=C) (pack:=pack) (C₀:=C₀)
      σ slot ζ imag W V point hd hm hr bound hM height hr50 ht hv budget run
  refine ⟨q,bitsQ,bad,H,hdq,hcoeff,mass,hden,hsize,hbad,hH,hH',?_,finish⟩
  obtain ⟨e,Gcost,hG,shift⟩ := manyPairShiftJet (MarkedProjection.denom J₀) W
  refine ⟨e,Gcost,hG,?_⟩
  intro exponent A Bcoord Hcoord hi hA geo priceQ priceM Djet Ljet row cap cost
    bits hrow hbits hcap hbit hcost
  exact shift (F:=F) (Y:=Fin d → ZMod (m^(2*n))) (σ.toRingHom.comp (algebraMap K F))
    imag hi (fun y => point (.ofAdd y)) n m exponent c (wideJet (2*n) m) deg R
    (B₀ * Real.exp (0 * P₀) + 2) ((m:ℝ)*R^(b+7)) A Bcoord Hcoord hA geo bits
    hrow hbits hcap hbit hcost (fun t : U => q t.2) bitsQ
    (fun t => hdq t.2) (fun t => hcoeff t.2) (fun t => hden t.2) hsize

#print axioms pairRealSingleCompleteN7
end Q484.JointCrystal
