import Q484.SignedFull.RealizedPhysical
import Q484.SignedFull.RegActualEmbedding
import Q484.SignedFull.CommonPhysicalCorrected
namespace Q484.Signed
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
theorem regActual {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ)
    (m k₁ d power : ℕ) (degree heightLoss loss C₁ E z t₀ : ℝ)
    {F Base S V Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Algebra Base ℂ] [FiniteDimensional Base F] [IsGalois Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (M P : ℝ)
    (register : RealizedRegister (Base := Base) r m k₁ d power degree heightLoss loss C₁ E z t₀
      row col scale idx marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
      (fun _ _ => 0) 0 1 1 M P)
    (τ : F →ₐ[ℚ] ℂ) (hτ : ∀ a : Base, τ (algebraMap Base F a) = algebraMap Base ℂ a) :
    ∀ (site : W),
    let letters := op site
    let σ := σ site
    let Dp₀ := (2:ℝ)^M
    ∀ (φ : F →ₐ[Base] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (hU : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I₀ J₀ → Fin L) (y : MarkPower I₀ J₀ r),
    let siteLetters := fun z => (letters z).map (eval (fun j => (signedSite row col scale idx i j : F)))
    let ρ := smoothR m
    let P₀ := (m:ℝ)*(degree)^(2*exponent d k₁)
    ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
    (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    {b₀ steps : ℕ}
    (model : S → Matrix Y Y F) (hletters : siteLetters = model)
    (hmodels : ∀ g : F ≃ₐ[Base] F,
      ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
        (direction : (Fin k₁ → Fin d) → ℂ),
        Four (relabelGroup g₀ S₀) degree heightLoss m direction ∧
        LocalizedLetters degree E (some t₀) power loss C₁ S₀ g₀ direction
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
    let matrix := letters
    let raw := fun q (j : Y × Y) => matrix q j.1 j.2
    let pairs : Finset (Y × Y) := Finset.univ
    let coef := fun q j => chartSubstitution row col scale idx (raw q j)
    let node := fun j => gridNode F (i j)
    let op := sampledOps (weightedLetters base coef pairs) digits u
    let poly := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • op t j) + (c t).map C
    let P := fun l k b => (C scalar : MvPolynomial (MarkParam I₀ J₀) F) * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    let B := (2:ℝ)^(P₀*ρ^E)
    ∀ (rank : ℕ) (δ₀ : ℝ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y) (hradius : radius = gridY m)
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
    ∃ ca ci : ℕ, physicalTileShape m degree d k₁ ca ci ∧
    RegisterModel (Fin H₀) (Fin ci) H₀ length N s ca (m^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^((m:ℝ)^12))
      ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-(P₀*ρ^t₀)))
      (Matrix.of fun l k => correctedSite row col r marks (φ.restrictScalars ℚ) U n hn (canonicalFrame U hU) hU i
        (P l k) y) := by
  intro site letters σ' Dp₀ φ U n hn hU L i y siteLetters ρ P₀ _ _
    S₀ b₀ steps model hletters hmodels scalar out input w c u hu p Bp Rp hBp hwp hcp hlp hBD hα ho hi
    base matrix raw' pairs coef node op' poly P' B rank δ₀ len hl hrank hradius hlen hc hl₀ hp₀ hw hcoef
    hc₀ hf hy hs hout hin
  obtain ⟨g,hg⟩ := regActualEmbedding τ hτ φ
  obtain ⟨g₀,direction,hfour,hlocal⟩ := hmodels g
  rw [← hletters] at hlocal
  rw [← hg] at hc hw hcoef hc₀ hs hout hin ⊢
  have hreg := (realizedPhysical r m k₁ d power degree heightLoss loss C₁ E z t₀
    row col scale idx marks H₀ N radius digits K σ x op raw 1 1 (fun _ => Equiv.refl Y)
    (fun _ _ => 0) 0 1 1 M P register site (τ:=τ) (g:=g) U n hn (canonicalFrame U hU) hU i y
    S₀ g₀ direction hfour hlocal scalar out input w c u hu hBp hwp hcp hlp hBD hα ho hi).2.2
  have eq : (fun z => op site z * (waveShear (Equiv.refl Y) (1 : Matrix Y Y F)).map
      (C : F →+* MvPolynomial V F) + (0 : Matrix Y Y F).map C) = letters := by
    funext z
    have hwave : waveShear (Equiv.refl Y) (1 : Matrix Y Y F) = 1 := rfl
    rw [hwave,Matrix.map_one _ (map_zero _) (map_one _),Matrix.map_zero _ (map_zero _),
      Matrix.mul_one,add_zero]
  simp only [eq] at hreg
  exact hreg rank δ₀ len hl hrank hradius hlen hc hl₀ hp₀ hw hcoef hc₀
    (exists_frame U hU).choose_spec hf hy hs hout hin

end Q484.Signed
