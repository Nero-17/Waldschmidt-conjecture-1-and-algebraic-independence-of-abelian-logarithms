import Q484.SignedFull.RetainedSplitParameters
import Q484.SignedFull.DirectRegActualPlain
import Q484.SignedFull.RetainedSplitParameters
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
theorem uniformRetainedPhysical {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d)
    (ha₀ : 0 < exponent d k₁) (budget : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) (d₀ t : ℕ)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀] (r : ℕ) :
    (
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
    RealizedRegister (Base := Base) r (seq j₀) k₁ d power (deg j₀) (heightLoss j₀) (budget+1) Cside C₁ E z t₀
      row col marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
      (fun _ _ => 0) 0 1 1 M P) →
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
    ∀ (site : W),
    let letters := op site
    let σ := σ site
    let Dp₀ := (2:ℝ)^M
    ∀ (φ : F →ₐ[Base] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (hU : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I₀ J₀ → Fin L) (y : MarkPower I₀ J₀ r),
    let siteLetters := fun z => (letters z).map (eval (fun j => gridNode F (i j)))
    let ρ := smoothR (seq j₀)
    let P₀ := ((seq j₀):ℝ)*((deg j₀))^(2*exponent d k₁)
    ∀ [Nonempty (Fin ⌈(X (seq j₀))^3⌉₊)] [NeZero ((seq j₀)^k₁)]
    (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod ((seq j₀)^k₁)))
    {b₀ steps : ℕ}
    (model : S → Matrix Y Y F) (hletters : siteLetters = model)
    (hmodels : ∀ g : F ≃ₐ[Base] F,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod ((seq j₀)^k₁)))ˣ)
        (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) (deg j₀) (heightLoss j₀) (seq j₀) direction ∧
        Q484.CompareFull.Split.LocalizedLetters (deg j₀) E (some t₀) power (budget+1) Cside C₁ S₀ g₀ direction
          (orbitEmbedding τ g).toRingHom Y model H₀ b₀ N steps)
    (scalar : F)
    (out : Word I₀ J₀ r → Matrix (sliceEndpoint H₀ length N s) Y F)
    (input : Matrix Y (sliceEndpoint H₀ length N s) F)
    (w : Fin (length*s) × Bool → ℕ → F) (c : Fin (length*s) × Bool → Matrix Y Y F)
    (u : Fin (length*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊)

    {p : ℕ} {Bp Rp : ℝ} (hBp : 0 ≤ Bp)
    (hwp : ∀ t j, j ∈ waveIndices radius → ‖σ (w t j)‖ ≤ Bp)
    (hcp : ∀ t i j, ‖σ (c t i j)‖ ≤ Bp * Dp₀^(p+1))
    (hlp : ∀ t z, (digits t z).length ≤ p)
    (hBD : 1 ≤ Bp*Dp₀^(p+1)) (hα : ‖σ scalar‖ ≤ Rp)
    (ho : ∀ i j, ‖σ (directionEndpoint r out i j)‖ ≤ Bp*Dp₀^(p+1))
    (hi : ∀ i j, ‖σ (input i j)‖ ≤ Bp*Dp₀^(p+1)),
    let base := entryBasis (Ξ := S) (X := Y) (F := F)
    let matrix : S → Matrix Y Y (MvPolynomial (MarkParam I₀ J₀) F) := letters
    let raw := fun q (j : Y × Y) => matrix q j.1 j.2
    let pairs : Finset (Y × Y) := Finset.univ
    let coef := raw
    let node := fun j => gridNode F (i j)
    let op := sampledOps (weightedLetters base coef pairs) digits u
    let poly := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • op t j) + (c t).map C
    let P := fun l k b => (C scalar : MvPolynomial (MarkParam I₀ J₀) F) * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    let B := (2:ℝ)^(P₀*ρ^E)
    ∀ (rank : ℕ) (δ₀ : ℝ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y) (hradius : radius = gridY (seq j₀))
    (hlen : 1 ≤ len)
    (hc : ∀ t, ((c t).map (φ.restrictScalars ℚ)).rank ≤ rank)
    (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((length*s:ℕ):ℝ) ≤ ρ)
    (hw : ∀ t j, j ∈ waveIndices radius → ‖φ.restrictScalars ℚ (w t j)‖ ≤ B)
    (hcoef : ∀ q d, d ∈ pairs → ‖φ.restrictScalars ℚ (eval node (coef q d))‖ ≤ B)
    (hc₀ : ∀ t i j, ‖φ.restrictScalars ℚ (c t i j)‖ ≤ B)
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I₀ J₀ U)⁻¹ k l‖ ≤ B)
    (hy : ‖y‖ ≤ B) (hs : ‖φ.restrictScalars ℚ scalar‖ ≤ B)
    (hout : ∀ b l j, ‖φ.restrictScalars ℚ (out b l j)‖ ≤ B)
    (hin : ∀ i j, ‖φ.restrictScalars ℚ (input i j)‖ ≤ B)
    ,
    ∃ ca ci : ℕ, physicalTileShape (seq j₀) (deg j₀) d k₁ ca ci ∧
    RegisterModel (Fin H₀) (Fin ci) H₀ length N s ca ((seq j₀)^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^(((seq j₀):ℝ)^12))
      ((2:ℝ)^(((seq j₀):ℝ)^12)) ((2:ℝ)^(-(P₀*ρ^t₀)))
      (Matrix.of fun l k => correctedSite row col r marks (φ.restrictScalars ℚ) U n hn (canonicalFrame U hU) hU i
        (P l k) y) := by
  rintro ⟨C₁,z,E,hcost,hT,price⟩
  refine ⟨C₁,z,E,hcost,hT,?_⟩
  intro b
  obtain ⟨Cside,hside,register⟩ := price b
  refine ⟨Cside,hside,?_⟩
  filter_upwards [register] with j₀ build
  intro F Base S Y W _ _ _ _ _ _ _ _ _ _ _
    row col marks length s H₀ N radius digits K _ σ x op raw M P sample τ hτ
  exact regActualPlain (Base := Base) r (seq j₀) k₁ d power (deg j₀) (heightLoss j₀)
    (budget+1) Cside C₁ E z t₀ row col marks H₀ N radius digits K σ x op raw M P
    (build (Base := Base) row col marks H₀ N radius digits K σ x op raw M P sample) τ hτ

#print axioms uniformRetainedPhysical
end Q484.Signed.Direct

