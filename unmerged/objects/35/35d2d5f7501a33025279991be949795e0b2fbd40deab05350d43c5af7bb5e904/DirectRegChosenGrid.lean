import Q484.SignedFull.DirectChosenGridBound
import Q484.SignedFull.DirectRegActualGrid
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
open Q484.HeightGrid.Direct
theorem regChosenGrid {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ)
    (row col : J₀ → I₀) (marks : MarkIndex I₀ J₀ → ℤ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (f : MvPolynomial (MarkIndex I₀ J₀) ℚ)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ) {k₁ d : ℕ} (hpositive : 0 < exponent d k₁)
    (D₁ : ℕ) (E t₀ : ℝ) :
    ∀ᶠ j₀ in atTop,
    let m := seq j₀
    let degree := (Δ j₀:ℝ)
    ∀ (power : ℕ) (heightLoss loss Cside C₁ z : ℝ),
    ∀ {F Base S Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Algebra Base ℂ] [FiniteDimensional Base F] [IsGalois Base F]
    [Fintype Y] [DecidableEq Y]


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
    (n : ℂ) (hn : n ≠ 0) (hU : U.det ≠ 0)
    (L : ℕ) (hL : 1 ≤ L) (hLen : L ≤ m^D₁) [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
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
    (rank len : ℕ) (δ₀ : ℝ)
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
      A v.val = fun l k b => (C scalar : MvPolynomial (MarkParam I₀ J₀) F) * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k),
    let ρ := smoothR m
    let P₀ := (m:ℝ)*degree^(2*exponent d k₁)
    let B := (2:ℝ)^(P₀*ρ^E)
    let precision := P₀*ρ^t₀
    (len:ℝ) ≤ ρ → ((length*s:ℕ):ℝ) ≤ ρ →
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
      (y : MarkPower I₀ J₀ r), ‖y‖ ≤ chosenGridBound r U f marks L →
    ∃ ca ci : ℕ, physicalTileShape m degree d k₁ ca ci ∧
    RegisterModel (Fin H₀) (Fin ci) H₀ length N s ca (m^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^((m:ℝ)^12))
      ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-precision))
      (Matrix.of fun l k => correctedSite row col r marks (φ.restrictScalars ℚ) U n hn (canonicalFrame U hU) hU i
        (A v l k) y) := by
  have he : 0 < 2 * exponent d k₁ := by positivity
  filter_upwards [chosenGridBound_scale r U f marks D₁ scale he E,
    chosenFrameNodes row col U scale D₁ he E] with j₀ hbound hf
  intro m degree power heightLoss loss Cside C₁ z F Base S Y W _ _ _ _ _ _ _ _ _ _ _
    length s H₀ N radius digits K _ σ x op raw M P register τ hτ V places site n hn hU L hL hLen _ _
    S₀ hmodels scalar out input w c u hu rank len δ₀ hl hrank hradius hlen A hA ρ P₀ B precision hl₀ hp₀ arch
  exact regActualGrid (Base := Base) r m k₁ d power degree heightLoss loss Cside C₁ E z t₀
    row col marks H₀ N radius digits K σ x op raw M P register τ hτ places site U n hn hU L S₀
    hmodels scalar out input w c u hu rank len δ₀ (chosenGridBound r U f marks L) precision
    hl hrank hradius hlen A hA le_rfl (hbound L hLen) hl₀ hp₀ (hf L hL hLen) arch

#print axioms regChosenGrid
end Q484.Signed.Direct
