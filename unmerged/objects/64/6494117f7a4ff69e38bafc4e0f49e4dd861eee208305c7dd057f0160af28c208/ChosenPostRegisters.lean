import Q484.SignedFull.DirectUniformRetainedPhysical
import Q484.SignedFull.DirectGridPolynomial
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 18000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async false

open Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.ReceivingFull
theorem chosenPostRegisters {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d)
    (ha₀ : 0 < exponent d k₁) (budget : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) (d₀ t : ℕ)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∃ C₁ z E : ℝ,
      ((d₀+7+2+8:ℕ):ℝ) ≤ C₁ ∧ 0 ≤ max (E+3) t₀ + 4 ∧
    ∀ b : ℕ, ∃ Cside : ℝ,
      (∀ P R : ℝ, 1 ≤ P → 8 ≤ R →
        let s := ((d₀+7+2+6:ℕ):ℝ) + 1
        let ℓ := ⌈P * R ^ (s + (max (E+3) t₀ + 4) + (t : ℝ) + 70 + ((b:ℝ)+1) + 1)⌉₊
        ((3 * (ℓ * ⌊R⌋₊ ^ 40) : ℕ) : ℝ) ≤ P*R^Cside) ∧
    ∀ᶠ j₀ in atTop,
    ∀ {F Base S Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Algebra Base ℂ] [FiniteDimensional Base F] [IsGalois Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀)
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F)) (raw : S → Matrix Y Y F)
    (M P : ℝ)
    (sample : TrimmedSample (Base := Base) row col r marks H₀ N radius digits K σ x op raw 1
      (fun _ => waveShear (Equiv.refl Y) (1 : Matrix Y Y F)) (fun _ _ => 0) 0 1 1 M P),
    ∀ (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base F a) = algebraMap Base ℂ a),
    ∀ {V : Type} (places : Finset V) (site : ↥places → W)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (L : ℕ),
    let ρ := smoothR (seq j₀)
    let P₀ := ((seq j₀):ℝ)*((deg j₀))^(2*exponent d k₁)
    ∀ [Nonempty (Fin ⌈(X (seq j₀))^3⌉₊)] [NeZero ((seq j₀)^k₁)]
    (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod ((seq j₀)^k₁)))
    {b₀ steps : ℕ}
    (hmodels : ∀ (v : ↥places) (i : MarkParam I₀ J₀ → Fin L) (g : F ≃ₐ[Base] F),
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod ((seq j₀)^k₁)))ˣ)
        (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) (deg j₀) (heightLoss j₀) (seq j₀) direction ∧
        Q484.CompareFull.Split.LocalizedLetters (deg j₀) E (some t₀) power (budget+1) Cside C₁ S₀ g₀ direction
          (orbitEmbedding τ g).toRingHom Y (fun z => (op (site v) z).map (eval (fun j => gridNode F (i j)))) H₀ b₀ N steps)
    (scalar : F)
    (out : Word I₀ J₀ r → Matrix (sliceEndpoint H₀ length N s) Y F)
    (input : Matrix Y (sliceEndpoint H₀ length N s) F)
    (w : Fin (length*s) × Bool → ℕ → F) (c : Fin (length*s) × Bool → Matrix Y Y F)
    (u : Fin (length*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊)

    {p : ℕ} {Bp Rp : ℝ} (hBp : 0 ≤ Bp)
    (hwp : ∀ (v : ↥places) t j, j ∈ waveIndices radius → ‖σ (site v) (w t j)‖ ≤ Bp)
    (hcp : ∀ (v : ↥places) t i j, ‖σ (site v) (c t i j)‖ ≤ Bp * ((2:ℝ)^M)^(p+1))
    (hlp : ∀ t z, (digits t z).length ≤ p)
    (hBD : 1 ≤ Bp*((2:ℝ)^M)^(p+1)) (hα : ∀ v, ‖σ (site v) scalar‖ ≤ Rp)
    (ho : ∀ (v : ↥places) i j, ‖σ (site v) (directionEndpoint r out i j)‖ ≤ Bp*((2:ℝ)^M)^(p+1))
    (hi : ∀ (v : ↥places) i j, ‖σ (site v) (input i j)‖ ≤ Bp*((2:ℝ)^M)^(p+1)),
    let base := entryBasis (Ξ := S) (X := Y) (F := F)
    let coef := fun (v : ↥places) q (j : Y × Y) => op (site v) q j.1 j.2
    let pairs : Finset (Y × Y) := Finset.univ
    let poly := fun (v : ↥places) t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • sampledOps (weightedLetters base (coef v) pairs) digits u t j) + (c t).map C
    let B := (2:ℝ)^(P₀*ρ^E)
    ∀ (rank : ℕ) (δ₀ : ℝ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y) (hradius : radius = gridY (seq j₀))
    (hlen : 1 ≤ len)
    (hc : ∀ (φ : F →ₐ[Base] ℂ) t, ((c t).map (φ.restrictScalars ℚ)).rank ≤ rank)
    (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((length*s:ℕ):ℝ) ≤ ρ)
    (hw : ∀ (φ : F →ₐ[Base] ℂ) t j, j ∈ waveIndices radius → ‖φ.restrictScalars ℚ (w t j)‖ ≤ B)
    (hcoef : ∀ (v : ↥places) (i : MarkParam I₀ J₀ → Fin L) (φ : F →ₐ[Base] ℂ) q d, d ∈ pairs → ‖φ.restrictScalars ℚ (eval (fun j => gridNode F (i j)) (coef v q d))‖ ≤ B)
    (hc₀ : ∀ (φ : F →ₐ[Base] ℂ) t i j, ‖φ.restrictScalars ℚ (c t i j)‖ ≤ B)
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I₀ J₀ U)⁻¹ k l‖ ≤ B)
    (bound : ℝ) (hy : bound ≤ B) (hs : ∀ (φ : F →ₐ[Base] ℂ), ‖φ.restrictScalars ℚ scalar‖ ≤ B)
    (hout : ∀ (φ : F →ₐ[Base] ℂ) b l j, ‖φ.restrictScalars ℚ (out b l j)‖ ≤ B)
    (hin : ∀ (φ : F →ₐ[Base] ℂ) i j, ‖φ.restrictScalars ℚ (input i j)‖ ≤ B)
    ,
    ∀ v ∈ places, ∀ (i : MarkParam I₀ J₀ → Fin L) (φ : F →ₐ[Base] ℂ) (y : MarkPower I₀ J₀ r), ‖y‖ ≤ bound →
    ∃ ca ci : ℕ, physicalTileShape (seq j₀) (deg j₀) d k₁ ca ci ∧
    RegisterModel (Fin H₀) (Fin ci) H₀ length N s ca ((seq j₀)^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^(((seq j₀):ℝ)^12))
      ((2:ℝ)^(((seq j₀):ℝ)^12)) ((2:ℝ)^(-(P₀*ρ^t₀)))
      (Matrix.of fun l k => correctedSite row col r marks (φ.restrictScalars ℚ) U n hn (canonicalFrame U hU) hU i
        (gridPolynomial places poly scalar word out input v l k) y) := by
  obtain ⟨C₁,z,E,hcost,hT,price⟩ := uniformRetainedPhysical hm hdeg hr hlg hk hdim₀ ha₀ budget power
    hloss hlog t₀ d₀ t I₀ J₀ r
  refine ⟨C₁,z,E,hcost,hT,?_⟩
  intro b
  obtain ⟨Cside,hside,register⟩ := price b
  refine ⟨Cside,hside,?_⟩
  filter_upwards [register] with j₀ build
  intro F Base S Y W _ _ _ _ _ _ _ _ _ _ _
    row col marks length s H₀ N radius digits K _ σ x op raw M P sample τ hτ
  intro V places site U n hn hU L ρ P₀ _ _ S₀ b₀ steps hmodels scalar out input w c u hu p Bp Rp hBp hwp hcp hlp hBD hα ho hi
    base coef pairs poly B rank δ₀ len hl hrank hradius hlen hc hl₀ hp₀ hw hcoef hc₀ hf bound hy hs hout hin v hv i φ y hys
  let v₀ : ↥places := ⟨v,hv⟩
  have eq := gridPolynomial_at places poly scalar word out input v₀
  change gridPolynomial places poly scalar word out input v = _ at eq
  rw [eq]
  exact build (Base := Base) row col marks H₀ N radius digits K σ x op raw M P sample τ hτ
    (site v₀) φ U n hn hU i y S₀ _ rfl (hmodels v₀ i) scalar out input w c u hu hBp
    (hwp v₀) (hcp v₀) hlp hBD (hα v₀) (ho v₀) (hi v₀) rank δ₀ len hl hrank hradius hlen (hc φ)
    hl₀ hp₀ (hw φ) (hcoef v₀ i φ) (hc₀ φ) hf (hys.trans hy) (hs φ) (hout φ) (hin φ)
#print axioms chosenPostRegisters
end Q484.Signed.Direct
