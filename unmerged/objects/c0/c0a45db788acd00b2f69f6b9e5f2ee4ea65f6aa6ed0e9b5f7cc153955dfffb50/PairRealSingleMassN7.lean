import Q484.JointCrystal.PairRealMassN7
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
  [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F] {d k m : ℕ} [NeZero (m^k)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
local notation "A₀" => JetIndex d ((wideJet k m)) × G
local notation "R₀" => Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊
local notation "U" => (Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊) × BoundedFrequency d m

theorem pairRealSingleMassN7 (σ : F →ₐ[ℚ] ℂ) (slot : R₀) (ζ : F) (imag : K)
    (W : Fin d → Unit × P J₀ → MvPolynomial (Unit × P J₀) K)
    (V : Matrix (Fin d) (Fin d) ℂ) (point : G → Unit → P J₀ → F)
    {aux d₀ v c : ℕ} {C pack C₀ B : ℝ} (hd : 0 < d) (hm : 1 ≤ m)
    (hr : 2 ≤ smoothR m) (bound : RegisterBound d d₀ m B)
    (hM : ∀ i j, ‖V i j‖ ≤ B)
    (height : ℕ) :
    let τ := σ.toRingHom
    let M := fun _ : Fin k => V
    let R := smoothR m
    let b := max (v+3) (max (d₀+1) (k+66+2) + 1)
    let dBox := max (k+75) (b+6)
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
    let J := wideJet k m
    let raw := fun u : U => productJet J (fun x : G => jetAtPoint (MarkedProjection.denom J₀) W (fun t : U => q t.2) (point x) u)
    ∀ (χ : G → G →* Fˣ), (∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val) →
      ∀ {r : ℕ} (idx : Fin r ≃ Fin k × Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (pick : Fin k → Fin ⌈(Q484.Scales.X m)^3⌉₊ × Fin d)
      (z : Fin k → ℤ), (∀ a, (z a).natAbs ≤ m) →
      let Z₀ := globalShiftIdeal τ J (fun _ => χ) divisionQ divisionQ_bijective (fun a => M a.1) idx
        (activeShift (activeEmbedding idx pick) z)
      (∀ a i j, ‖Z₀ a i j‖ ≤ H) ∧
      ∀ a : R₀, ∃ L E' : Matrix A₀ A₀ ℂ,
        (raw (a,activeFrequency (m:=m) idx pick z a)).map τ = Z₀ a + L + E' ∧
        L.rank ≤ bad * (jetIndices d J).card ∧
        ∀ i j, ‖E' i j‖ ≤ (1/2:ℝ)^(cutoff/4) := by
  intro τ M R b dBox cutoff P₀ M₀ deg B₀ T hr50 ht hv budget run
  obtain ⟨q,degQ,bitsQ,A,deleted,ℓ,heq,hA,hdeg,hden,hcoeff,hsize,hheight,_,_,hl,hr1,hℓ,_,hleft,_⟩ := run
  obtain ⟨_,_,_,hw,herr⟩ := chainWideRates (D:=aux) (d₀:=d₀) (k:=k) (v:=v) hm hr
  obtain ⟨hdeg',hcoeff'⟩ := chainWideCoeff (D:=aux) q hr1 hw hdeg hcoeff hsize hheight 1 1 1 (Q₀:=1) (F₀:=0) le_rfl le_rfl
  obtain ⟨bad,hbad,hdel⟩ := chainWideBad (J:=wideJet k m) hd hr1
    ((Nat.le_mul_of_pos_left _ hl).trans hℓ)
  obtain ⟨H,hH,hH',hbound⟩ := bound
  have mass := (pairRealMassN7 σ q P₀ hr50 ht hv height hdeg' hcoeff' budget).2
  refine ⟨fun u => q (slot,u),bitsQ,bad,H,fun u => hdeg' (slot,u),
    fun u => hcoeff' (slot,u),fun u => mass (slot,u),fun u => hden (slot,u),
    (le_add_of_nonneg_left hA).trans hheight,
    hbad,hH,hH',?_⟩
  intro J raw χ hχ r idx pick z hz Z₀
  refine ⟨hbound τ J (fun _ => χ) divisionQ divisionQ_bijective M (fun _ => hM) idx
    (fun _ : Unit => activeEmbedding idx pick) () z hz,?_⟩
  intro a
  obtain ⟨L,E',he,hL,hE⟩ := hleft χ hχ slot (activeFrequency (m:=m) idx pick z a)
  refine ⟨L,E',?_,hL.trans (heq ▸ hdel),fun i j => (hE i j).trans herr⟩
  have haxis : frequencyIdeal τ (fun _ => χ) divisionQ divisionQ_bijective
      (fun t => M t.1) J slot (activeFrequency (m:=m) idx pick z a) = Z₀ a := by
    simp only [Z₀, M, globalShiftIdeal, frequencyIdeal, activeFrequency_val idx pick z hz]
    rfl
  exact he.trans (congrArg (fun mat => mat + L + E') haxis)
#print axioms pairRealSingleMassN7
end Q484.JointCrystal

