import Q484.SignedFull.DirectGridLocalBounds
import Q484.SignedFull.DirectRegActualPlain
import Q484.SignedFull.RegisterMono
import Q484.SignedFull.CommonPhysicalCorrected
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Upper Q484.Quant Q484.MovingCompare Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
open Q484.Height Q484.Crystal Q484.Readout Q484.CompareFull Q484.Division
open Q484.Local Q484.Mixed NumberField IsDedekindDomain
open scoped NumberField Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192
set_option Elab.async true

open Q484.TraceNext Q484.Scales Q484.Corners Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.ReceivingFull
theorem regActualGrid {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ)
    (m k₁ d power : ℕ) (degree heightLoss loss Cside C₁ E z t₀ : ℝ)
    {F Base S Y W : Type} [Field F] [NumberField F]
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
    (register : RealizedRegister (Base := Base) r m k₁ d power degree heightLoss loss Cside C₁ E z t₀
      row col marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
      (fun _ _ => 0) 0 1 1 M P)
    (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base F a) = algebraMap Base ℂ a)
    {V : Type} (places : Finset V) (site : ↥places → W)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (L : ℕ) [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
    (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (hmodels : ∀ (v : ↥places) (i : MarkParam I₀ J₀ → Fin L) (g : F ≃ₐ[Base] F),
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
        (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) degree heightLoss m direction ∧
        Q484.CompareFull.Split.LocalizedLetters degree E (some t₀) power loss Cside C₁ S₀ g₀ direction
          (orbitEmbedding τ g).toRingHom Y
          (fun z => (op (site v) z).map (eval (fun j => gridNode F (i j)))) H₀ length N s)
    (scalar : F)
    (out : Word I₀ J₀ r → Matrix (sliceEndpoint H₀ length N s) Y F)
    (input : Matrix Y (sliceEndpoint H₀ length N s) F)
    (w : Fin (length*s) × Bool → ℕ → F) (c : Fin (length*s) × Bool → Matrix Y Y F)
    (u : Fin (length*s) × Bool → ℕ → ℤ)
    (hu : ∀ t j, j ∈ waveIndices radius → |u t j| ≤ (2 : ℤ)^(waveBit t) * ⌊radius^3/2⌋₊)
    (rank len : ℕ) (δ₀ bound precision : ℝ)
    (hl : ∀ t z, (digits t z).length ≤ len)
    (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y) (hradius : radius = gridY m)
    (hlen : 1 ≤ len)
    (A : V → sliceWords length s × sliceEndpoint H₀ length N s → sliceEndpoint H₀ length N s →
      Word I₀ J₀ r → MvPolynomial (MarkParam I₀ J₀) F)
    (hA : ∀ v : ↥places,
      let base := entryBasis (Ξ := S) (X := Y) (F := F)
      let coef := fun q (j : Y × Y) => op (site v) q j.1 j.2
      let ops := sampledOps (weightedLetters base coef Finset.univ) digits u
      let poly := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • ops t j) + (c t).map C
      A v.val = fun l k b => (C scalar : MvPolynomial (MarkParam I₀ J₀) F) * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k) :
    let ρ := smoothR m
    let P₀ := (m:ℝ)*degree^(2*exponent d k₁)
    let B := (2:ℝ)^(P₀*ρ^E)
    precision ≤ P₀*ρ^t₀ → bound ≤ B →
    (len:ℝ) ≤ ρ → ((length*s:ℕ):ℝ) ≤ ρ →
    (∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I₀ J₀ U)⁻¹ k l‖ ≤ B) →
    (∀ φ : F →ₐ[Base] ℂ,
      (∀ t, ((c t).map (φ.restrictScalars ℚ)).rank ≤ rank) ∧
      (∀ t j, j ∈ waveIndices radius → ‖φ.restrictScalars ℚ (w t j)‖ ≤ B) ∧
      (∀ (v : ↥places) (i : MarkParam I₀ J₀ → Fin L) q a b,
        ‖φ.restrictScalars ℚ (eval (fun j => gridNode F (i j)) (op (site v) q a b))‖ ≤ B) ∧
      (∀ t i j, ‖φ.restrictScalars ℚ (c t i j)‖ ≤ B) ∧
      ‖φ.restrictScalars ℚ scalar‖ ≤ B ∧
      (∀ b l j, ‖φ.restrictScalars ℚ (out b l j)‖ ≤ B) ∧
      (∀ i j, ‖φ.restrictScalars ℚ (input i j)‖ ≤ B)) →
    ∀ v ∈ places, ∀ (i : MarkParam I₀ J₀ → Fin L) (φ : F →ₐ[Base] ℂ)
      (y : MarkPower I₀ J₀ r), ‖y‖ ≤ bound →
    ∃ ca ci : ℕ, physicalTileShape m degree d k₁ ca ci ∧
    RegisterModel (Fin H₀) (Fin ci) H₀ length N s ca (m^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^((m:ℝ)^12))
      ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-precision))
      (Matrix.of fun l k => correctedSite row col r marks (φ.restrictScalars ℚ) U n hn (canonicalFrame U hU) hU i
        (A v l k) y) := by
  intro ρ P₀ B hprec hbound hl₀ hp₀ hf arch v hv i φ y hy
  let j : ↥places := ⟨v,hv⟩
  obtain ⟨hc,hw,hcoef,hc₀,hs,hout,hin⟩ := arch φ
  have hp : 0 < ((2:ℝ)^M)^(len+1) := by positivity
  obtain ⟨Bp,hBp,hwp,hcp,hBD,ho,hi⟩ := gridLocalBounds (σ (site j)) hp
    (waveIndices radius) w c (directionEndpoint r out) input
  have step := regActualPlain (Base := Base) r m k₁ d power degree heightLoss loss Cside C₁ E z t₀
    row col marks H₀ N radius digits K σ x op raw M P register τ hτ (site j) φ U n hn hU i y
    S₀ _ rfl (hmodels j i) scalar out input w c u hu hBp hwp hcp hl hBD
    (le_refl ‖σ (site j) scalar‖) ho hi
  obtain ⟨ca,ci,shape,reg⟩ := step rank δ₀ len hl hrank hradius hlen hc hl₀ hp₀ hw
    (fun q a _ => hcoef j i q a.1 a.2) hc₀ hf (hy.trans hbound) hs hout hin
  have eq : A v = _ := hA j
  rw [eq]
  exact ⟨ca,ci,shape,reg.mono le_rfl le_rfl le_rfl
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hprec))⟩

#print axioms regActualGrid
end Q484.Signed.Direct
