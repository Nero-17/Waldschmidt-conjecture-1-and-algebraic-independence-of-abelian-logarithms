import Q484.SignedFull.UniformRaw
import Q484.SignedFull.ActualTailWord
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
def RealizedRegister {I₀ J₀ : Type} [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ)
    (m k₁ d power : ℕ) (degree heightLoss loss C₁ E z t₀ : ℝ)
    {F Base S V Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (U₀ T : Matrix Y Y F) (π : W → Equiv.Perm Y) (lift : W → S → Matrix Y Y F)
    (deleted q e : ℕ) (M P : ℝ)
    : Prop :=
    ∀ (site : W),
    let letters := op site
    let corr := waveShear (π site) T
    let σ := σ site
    let point := x site
    let actual := fun z => raw z * U₀
    let Dp₀ := (2:ℝ)^M
    let δp := (2:ℝ)^(-40*P)
    ∀ {τ : F →ₐ[ℚ] ℂ} {g : F ≃ₐ[Base] F}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I₀ J₀ → Fin L) (y : MarkPower I₀ J₀ r),
    let siteLetters := fun z => (letters z).map (eval (fun j => (signedSite row col scale idx i j : F)))
    let ρ := smoothR m
    let P₀ := (m:ℝ)*(degree)^(2*exponent d k₁)
    let Q := (some t₀).elim (m:ℝ) (fun _ => P₀)
    let ε₀ := (some t₀).elim ((2:ℝ)^(-2*P₀)) (fun t => (2:ℝ)^(-(P₀*ρ^(max (E+3) t + 2 + 1))))
    let err := (2:ℝ)^(Q*ρ^E)*(ε₀+(2:ℝ)^(-2*(m:ℝ)^3)) + (some t₀).elim ((2:ℝ)^(-P₀*ρ)) (fun _ => ε₀)
    let cost := (2:ℝ)^(P₀*ρ^(3*(2*z)+1))
    let bound := (2:ℝ)^((m:ℝ)^10)
    let size := max 1 ((2:ℝ)^(P₀*(2*ρ)^(2*(z+1)+1))) + err
    ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
    (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
    (direction : (Fin k₁ → Fin d) → ℂ)
    (hfour : Four (relabelGroup g₀ S₀) (degree) (heightLoss) m direction)
    {b₀ steps : ℕ}
    (hlocal : LocalizedLetters (degree) E (some t₀) power loss C₁ S₀ g₀ direction
      (orbitEmbedding τ g).toRingHom Y siteLetters H₀ b₀ N steps)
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
    let matrix : S → Matrix Y Y (MvPolynomial V F) := fun q => letters q * corr.map (C : F →+* MvPolynomial V F) + (lift site q).map C
    let raw := fun q (j : Y × Y) => matrix q j.1 j.2
    let pairs : Finset (Y × Y) := Finset.univ
    let coef := fun q j => chartSubstitution row col scale idx (raw q j)
    let node := fun j => gridNode F (i j)
    let op := sampledOps (weightedLetters base coef pairs) digits u
    let poly := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial (MarkParam I₀ J₀) F) • op t j) + (c t).map C
    let P := fun l k b => (C scalar : MvPolynomial (MarkParam I₀ J₀) F) * Q484.Tensor.sliceMatrix poly word ((out b).map C) (input.map C) l k
    let rawOp := sampledOps (weightedLetters base raw pairs) digits u
    let ops := fun t => (∑ j ∈ waveIndices radius, (C (w t j) : MvPolynomial V F) • rawOp t j) + (c t).map C
    let shift := fun l k => (C scalar : MvPolynomial V F) * Q484.Tensor.sliceMatrix ops word
      ((directionEndpoint r out).map C) (input.map C) l k
    let Mp := fun t => (∑ j ∈ waveIndices radius, w t j • ((digits t (u t j)).map actual).prod) + c t
    (∀ {dop dw dc dout din dα : ℕ},
      (∀ z i j, clearsGrid dop ((letters z * corr.map (C : F →+* MvPolynomial V F)) i j)) →
      (∀ t j, j ∈ waveIndices radius → ∃ z : 𝓞 F, (dw : F) * w t j = algebraMap (𝓞 F) F z) →
      (∀ t i j, ∃ z : 𝓞 F, (dc : F) * c t i j = algebraMap (𝓞 F) F z) →
      (∀ i j, ∃ z : 𝓞 F, (dout : F) * directionEndpoint r out i j = algebraMap (𝓞 F) F z) →
      (∀ i j, ∃ z : 𝓞 F, (din : F) * input i j = algebraMap (𝓞 F) F z) →
      (∃ z : 𝓞 F, (dα : F) * scalar = algebraMap (𝓞 F) F z) →
      let den := sliceDenom dα dout (Nat.lcm (dw * (Nat.lcm dop (q^(2*e)))^p) dc) din (length*s)
      ∀ l k, clearsGrid den (shift l k) ∧ clearsGrid den (chartSubstitution row col scale idx (shift l k))) ∧
    (∀ l k, chartWords r id (chartSubstitution row col scale idx (shift l k)) (P l k) = P l k ∧
      localPair (Rp*(Bp*Dp₀^(p+1))^(length*s+2)) (Rp*((Bp*(max δp δp*Dp₀^p))*(Bp*Dp₀^(p+1))^(length*s+1)))
        (σ (scalar * Q484.Tensor.sliceMatrix Mp word (directionEndpoint r out) input l k))
        (eval point (MvPolynomial.map σ (chartSubstitution row col scale idx (shift l k))))) ∧
    ∃ v : OrbitLetters τ g radius (sampledLetters base coef pairs node) digits,
    Fintype.card v.H = H₀ ∧ 0 ≤ v.U ∧ v.U = v.V ∧ v.U ≤ bound ∧
    v.digitSize = size ∧ v.digitError = err ∧ v.matrixSize = cost ∧
    physicalTileShape m degree d k₁ (Fintype.card v.A) (Fintype.card v.I) ∧
    Fintype.card v.H*Fintype.card v.A*Fintype.card v.I - H₀*N^b₀ ≤ ⌊((H₀*N^b₀:ℕ):ℝ)/ρ^3⌋₊ ∧
    let B := (2:ℝ)^(P₀*ρ^E)
    ∀ (rank : ℕ) (δ₀ : ℝ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hrank : (rank:ℝ) ≤ δ₀*Fintype.card Y) (hradius : radius = gridY m)
    (hlen : 1 ≤ len)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (hl₀ : (len:ℝ) ≤ ρ) (hp₀ : ((length*s:ℕ):ℝ) ≤ ρ)
    (hw : ∀ t j, j ∈ waveIndices radius → ‖orbitEmbedding τ g (w t j)‖ ≤ B)
    (hcoef : ∀ q d, d ∈ pairs → ‖orbitEmbedding τ g (eval node (coef q d))‖ ≤ B)
    (hc₀ : ∀ t i j, ‖orbitEmbedding τ g (c t i j)‖ ≤ B)
    (hframe : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I₀ J₀ U)⁻¹ k l‖ ≤ B)
    (hy : ‖y‖ ≤ B) (hs : ‖orbitEmbedding τ g scalar‖ ≤ B)
    (hout : ∀ b l j, ‖orbitEmbedding τ g (out b l j)‖ ≤ B)
    (hin : ∀ i j, ‖orbitEmbedding τ g (input i j)‖ ≤ B)
    ,
    RegisterModel v.H v.I H₀ length N s (Fintype.card v.A) (m^11)
      ⌊(Fintype.card Y:ℝ)/stationWeight ρ δ₀⌋₊ ((2:ℝ)^((m:ℝ)^12))
      ((2:ℝ)^((m:ℝ)^12)) ((2:ℝ)^(-(P₀*ρ^t₀)))
      (Matrix.of fun l k => correctedSite row col r marks (orbitEmbedding τ g) U n hn Ω hτ i
        (chartWords r id (chartSubstitution row col scale idx (shift l k)) (P l k)) y)

theorem uniformRealized {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (t₀ : ℝ) (c₁ : ℕ) {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 6*z+1 ≤ E)
    (I₀ J₀ : Type) [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)] (r : ℕ) :
    ∀ᶠ j₀ in atTop,
    ∀ {F Base S V Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (U₀ T : Matrix Y Y F) (π : W → Equiv.Perm Y) (lift : W → S → Matrix Y Y F)
    (deleted q e : ℕ) (M P : ℝ)
    (sample : TrimmedSample (Base := Base) row col scale idx r marks H₀ N radius digits K σ x op raw U₀
      (fun v => waveShear (π v) T) lift deleted q e M P),
    let ρ := smoothR (seq j₀)
    ((1-T).rank:ℝ)*ρ^31 ≤ (Fintype.card Y:ℝ)*(2*(c₁:ℝ)) →
    ((1-U₀).rank:ℝ)*ρ^31 ≤ (Fintype.card Y:ℝ)*(2*(c₁:ℝ)) →
    (deleted:ℝ)*ρ^31 ≤ Fintype.card Y →
    RealizedRegister (Base := Base) r (seq j₀) k₁ d power (deg j₀) (heightLoss j₀) loss C₁ E z t₀
      row col scale idx marks H₀ N radius digits K σ x op raw U₀ T π lift deleted q e M P := by
  filter_upwards [uniformRaw hm hdeg hr hlg hk hdim₀ ha₀ hC loss power hloss hlog t₀ c₁
    hc₀ hc hz hz₀ hCz hE I₀ J₀ r] with j₀ price
  intro F Base S V Y W _ _ _ _ _ _ _ _
    row col scale idx marks length s H₀ N radius digits K _ σ x op raw U T π lift deleted q e M P sample ρ₀ ht hu₀ hd
  unfold RealizedRegister
  intro site letters corr' σ' point actual Dp₀ δp τ g U' n hn Ω hτ L i y siteLetters
    ρ P₀ Q ε₀ err cost bound size _ _ S₀ g₀ direction hfour b₀ steps hlocal
    scalar out input w c u hu p Bp Rp hBp hwp hcp hlp hBD hα ho hi
    base matrix raw' pairs coef node op' poly P' rawOp ops shift Mp
  obtain ⟨den,pair,v,hh,hu,huv,hu',hs,he,hmat,hshape,hpad,build⟩ :=
    price (Base := Base) row col scale idx marks H₀ N radius digits K σ x op raw U
      (fun v => waveShear (π v) T) lift deleted q e M P sample
      site (τ := τ) (g := g) U' n hn Ω hτ i y S₀ g₀ direction hfour hlocal scalar out input w c u hu hBp hwp hcp hlp hBD hα ho hi
  refine ⟨den,pair,v,hh,hu,huv,hu',hs,he,hmat,hshape,hpad,?_⟩
  intro B rank δ₀ len hl
  exact build rank δ₀ len hl T (π site) rfl ht hu₀ hd

#print axioms uniformRealized
end Q484.Signed

