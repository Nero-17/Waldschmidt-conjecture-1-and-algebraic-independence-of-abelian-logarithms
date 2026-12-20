import Q484.HeightFull.ChosenPsiDyadicExtend
import Q484.SingleCrystal.ChainWidePhysical
namespace Q484.JointCrystal
open Q484.Height Q484.PositiveSection
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open Q484.HeightFull MvPolynomial Filter Topology
open scoped Classical Matrix
set_option maxHeartbeats 4600000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open Q484.Scales MarkedProjection ComplexFactor
variable {I K F : Type} [Fintype I] {J₀ : I → Type} [∀ i, Fintype (J₀ i)]
  [Field K] [Field F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d ((wideJet k m)) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m

theorem entry77FullDyadicBounds (τ : F →+* ℂ) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (r₀ : R₀) (M : Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    {aux d₀ v c : ℕ} {C pack C₀ B : ℝ} (hd : 0 < d) (hm : 1 ≤ m)
    (hr : 2 ≤ smoothR m) (bound : RegisterBound d d₀ m B)
    (hM : ∀ i j, ‖M i j‖ ≤ B)
    (n D₀ d₁ : ℕ) {Q₀ F₀ : ℝ} (hQ : 1 ≤ Q₀) (hF : 0 ≤ F₀) :
    let R := smoothR m
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
    let cutoff := ⌈precision 0 m aux * R^((d₀+1:ℕ):ℝ)⌉₊
    let P₀ := precision 0 m aux
    let M₀ := ⌈P₀ * R ^ ((dBox+1:ℕ):ℝ)⌉₊
    let deg := ((n+1) * (D₀+d₁+2) + 2) * (M₀+1)
    let B₀ := Real.exp (((↑(n+1 : ℕ) : ℝ) * (3 + Real.log Q₀) + 2) * M₀)
    WideDyadicOutput τ ζ imag W (fun _ : Fin k => M) point (b+7) c ((d₀+1:ℕ):ℝ) C pack C₀ →
    ∃ (q : BoundedFrequency d m → MvPolynomial (Unit × P J₀) K) (bitsQ bad : ℕ) (H : ℝ),
    (∃ (D : ℕ) (G₀ : ℝ), 0 ≤ G₀ ∧ (D:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ G₀ + bitsQ * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
      let p := fun u => MvPolynomial.map (algebraMap K F) (q u)
      (∀ u, (p u).totalDegree ≤ D) ∧
      (∀ u j, ∃ x y : ℤ, (2:F)^bitsQ * (p u).coeff j = (x:F)+(y:F)*algebraMap K F imag) ∧
      (∀ (ψ : F →+* ℂ) u j, ‖ψ ((p u).coeff j)‖ ≤ Real.exp G₀)) ∧
    (∀ u, (q u).totalDegree ≤ deg) ∧
    (∀ u (ψ : K →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ B₀ * Real.exp (F₀ * P₀) + 2) ∧
    (∀ u j, ∃ a b : ℤ, (2:K)^bitsQ * (q u).coeff j = (a:K) + (b:K)*imag) ∧
    (bitsQ:ℝ) * Real.log 2 ≤ (m:ℝ)*R^(b+7) ∧
    bad * ⌊R⌋₊ ^ 40 ≤ 2 * Fintype.card G ∧ 1 ≤ H ∧ H + 1 ≤ (2:ℝ)^((m:ℝ)*R^(d₀-4)) ∧
    let J := wideJet k m
    let raw := fun u => productJet J (fun x : G => jetAtPoint (MarkedProjection.denom J₀) W q (point x) u)
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (pick : Fin k → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun _ => M) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : R₀, ∃ L E' : Matrix A₀ A₀ ℂ,
        (raw (activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by
  intro R b dBox cutoff P₀ M₀ deg B₀ run
  obtain ⟨q,degQ,bitsQ,A,deleted,ℓ,heq,hA,hdeg,hden,hcoeff,hsize,hheight,_,_,hl,hr1,hℓ,_,hleft,_⟩ := run
  obtain ⟨_,_,_,hw,herr⟩ := chainWideRates (D:=aux) (d₀:=d₀) (k:=k) (v:=v) hm hr
  obtain ⟨hdeg',hcoeff'⟩ := chainWideCoeff (D:=aux) q hr1 hw hdeg hcoeff hsize hheight n D₀ d₁ hQ hF
  obtain ⟨bad,hbad,hdel⟩ := chainWideBad (J:=wideJet k m) hd hr1
    ((Nat.le_mul_of_pos_left _ hl).trans hℓ)
  obtain ⟨H,hH,hH',hbound⟩ := bound
  refine ⟨fun u => q (r₀,u),bitsQ,bad,H,?_,fun u => hdeg' (r₀,u),fun u => hcoeff' (r₀,u),fun u => hden (r₀,u),(le_add_of_nonneg_left hA).trans hheight,
    hbad,hH,hH',?_⟩
  · refine ⟨degQ,A,hA,hsize,hheight,?_⟩
    exact Q484.Signed.Direct.psiDyadicExtend (algebraMap K F) imag (fun u => q (r₀,u))
      (fun u => hdeg (r₀,u)) (fun u => hden (r₀,u)) (fun ψ u => hcoeff ψ (r₀,u))
  intro J raw χ hχ r idx pick z hz Z₀
  refine ⟨hbound τ J (fun _ => χ) divisionQ divisionQ_bijective (fun _ : Fin k => M) (fun _ => hM) idx
    (fun _ : Unit => activeEmbedding idx pick) () z hz,?_⟩
  intro a
  obtain ⟨L,E',he,hL,hE⟩ := hleft χ hχ r₀ (activeFrequency (m:=m) idx pick z a)
  refine ⟨L,E',?_,hL.trans (heq ▸ hdel),fun i j => (hE i j).trans herr⟩
  have haxis : frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
      (fun _ => M) J a (activeFrequency (m:=m) idx pick z a) = Z₀ a := by
    simp only [Z₀, globalShiftIdeal, frequencyIdeal, activeFrequency_val idx pick z hz]
  exact he.trans (congrArg (fun mat => mat + L + E') haxis)
#print axioms entry77FullDyadicBounds
end Q484.JointCrystal


