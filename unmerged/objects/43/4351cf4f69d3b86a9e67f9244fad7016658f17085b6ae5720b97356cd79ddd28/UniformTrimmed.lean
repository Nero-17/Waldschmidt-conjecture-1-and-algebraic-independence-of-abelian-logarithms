import Q484.SignedFull.TrimmedPadding
import Q484.SignedFull.UniformFourPadding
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
theorem uniformTrimmed {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d : ℕ} (hk : 2 ≤ k₁) (hdim₀ : 0 < d) {C₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hC : 0 ≤ C₁) (loss : ℝ) (power : ℕ)
    {heightLoss : ℕ → ℝ} (hloss : ∀ᶠ i in atTop, 1 ≤ heightLoss i)
    (hlog : (fun i => Real.log (heightLoss i)) =o[atTop] (fun i => Real.log (deg i)))
    (target : Option ℝ) {c z E : ℝ}
    (hc₀ : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hc : 0 < c) (hz : 41 ≤ z)
    (hz₀ : 10*c ≤ z) (hCz : C₁ ≤ z) (hE : 2*(2*(z+1)+1) ≤ E) :
    ∀ᶠ j₀ in atTop,
    ∀ {F Base S V I₀ J₀ Y W : Type} [Field F] [NumberField F]
    [Field Base] [NumberField Base] [Algebra Base F] [IsScalarTower ℚ Base F]
    [Fintype Y] [DecidableEq Y] [Fintype I₀] [DecidableEq I₀] [Fintype J₀] [DecidableEq J₀]
    [Fintype (Col I₀ J₀)] [DecidableEq (Col I₀ J₀)]
    (row col : J₀ → I₀) (scale : ℕ) (idx : V → Option (MarkIndex I₀ J₀))
    (r : ℕ) (marks : MarkIndex I₀ J₀ → ℤ)
    {length s : ℕ} (H₀ N : ℕ) (radius : ℝ) (digits : Fin (length*s) × Bool → ℤ → List S)
    (K : W → Type) [∀ v, NormedField (K v)] (σ : ∀ v, F →+* K v)
    (x : ∀ v, MarkParam I₀ J₀ → K v)
    (op : W → S → Matrix Y Y (MvPolynomial V F)) (raw : S → Matrix Y Y F)
    (U : Matrix Y Y F) (corr : W → Matrix Y Y F) (lift : W → S → Matrix Y Y F)
    (deleted q e : ℕ) (M P : ℝ)
    (sample : TrimmedSample (Base := Base) row col scale idx r marks H₀ N radius digits K σ x op raw U corr lift deleted q e M P) (site : W),
    let letters := op site
    let corr := corr site
    let σ := σ site
    let point := x site
    let actual := fun z => raw z * U
    let rc := (1-corr).rank
    let rl := deleted + (1-U).rank + rc
    let Dp₀ := (2:ℝ)^M
    let δp := (2:ℝ)^(-40*P)
    ∀ {τ : F →ₐ[ℚ] ℂ} {g : F ≃ₐ[Base] F}
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (hτ : U.det ≠ 0)
    {L : ℕ} (i : MarkParam I₀ J₀ → Fin L) (y : MarkPower I₀ J₀ r),
    let siteLetters := fun z => (letters z).map (eval (fun j => (signedSite row col scale idx i j : F)))
    let m := seq j₀
    let ρ := smoothR m
    let P₀ := (m:ℝ)*(deg j₀)^(2*exponent d k₁)
    let Q := target.elim (m:ℝ) (fun _ => P₀)
    let ε₀ := target.elim ((2:ℝ)^(-2*P₀)) (fun t => (2:ℝ)^(-(P₀*ρ^(max (E+3) t + 2 + 1))))
    let err := (2:ℝ)^(Q*ρ^E)*(ε₀+(2:ℝ)^(-2*(m:ℝ)^3)) + target.elim ((2:ℝ)^(-P₀*ρ)) (fun _ => ε₀)
    let cost := (2:ℝ)^(P₀*ρ^(3*(2*z)+1))
    let bound := (2:ℝ)^((m:ℝ)^10)
    let size := max 1 ((2:ℝ)^(P₀*(2*ρ)^(2*(z+1)+1))) + err
    ∀ [Nonempty (Fin ⌈(X m)^3⌉₊)] [NeZero (m^k₁)]
    (S₀ : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁)))
    (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ)
    (direction : (Fin k₁ → Fin d) → ℂ)
    (hfour : Four (relabelGroup g₀ S₀) (deg j₀) (heightLoss j₀) m direction)
    {b₀ steps : ℕ}
    (hlocal : LocalizedLetters (deg j₀) E target power loss C₁ S₀ g₀ direction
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
    let b := ⌊((H₀*N^b₀ : ℕ):ℝ) / ρ^3⌋₊ + rc + rl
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
    physicalTileShape m (deg j₀) d k₁ (Fintype.card v.A) (Fintype.card v.I) ∧
    Fintype.card v.H*Fintype.card v.A*Fintype.card v.I - H₀*N^b₀ ≤ ⌊((H₀*N^b₀:ℕ):ℝ)/ρ^3⌋₊ ∧
    ∀ (fee rank digits₀ : ℕ)
    (len : ℕ) (hl : ∀ t z, (digits t z).length ≤ len)
    (hfee : len*b ≤ fee)
    (hlen : 1 ≤ len)
    (hc : ∀ t, ((c t).map (orbitEmbedding τ g)).rank ≤ rank)
    (R δ coreBound cap entryBound budget tolerance : ℝ)
    (hR : 0 ≤ R) (hd : 0 ≤ δ) (hb : 0 ≤ coreBound)
    (B : ℝ) (hB : 0 ≤ B)
    (hw : ∀ t j, j ∈ waveIndices radius → ‖orbitEmbedding τ g (w t j)‖ ≤ B)
    (herr : (waveIndices radius).card * B * ((max 1 (Fintype.card Y : ℝ))^len * ((len+1 : ℕ) : ℝ) * v.digitSize^len * v.digitError) ≤ δ)
    (hsize : (waveIndices radius).card * B * (max 1 |(Fintype.card v.H : ℝ) * v.matrixSize|)^len ≤ coreBound)
    (A D₀ E : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D₀)
    (hcoef : ∀ q d, d ∈ pairs → ‖orbitEmbedding τ g (eval node (coef q d))‖ ≤ A)
    (hunit : 1 ≤ D₀)
    (hc₀ : ∀ t i j, ‖orbitEmbedding τ g (c t i j)‖ ≤ E)
    (hact : (waveIndices radius).card * (B * (max 1 ((Fintype.card Y : ℝ) * (pairs.card * (A * D₀))))^len) + E + δ ≤ R)
    (hframe : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (frame mass scaleBound outBound inBound : ℝ)
    (hf : 0 ≤ frame)
    (hf' : ∀ j l, ∑ k, nodeMass (Algebra.ofId ℚ ℂ) L ((shearPoly row col).adjugate j k) *
      ‖(samplePeriodMatrix I₀ J₀ U)⁻¹ k l‖ ≤ frame)
    (hy : ‖y‖ ≤ mass) (hs : ‖orbitEmbedding τ g scalar‖ ≤ scaleBound)
    (hout : ∀ b l j, ‖orbitEmbedding τ g (out b l j)‖ ≤ outBound)
    (houtput : (Fintype.card (Word I₀ J₀ r) : ℝ) *
      ((Fintype.card (Col I₀ J₀) : ℝ)^(2*r) * frame^(2*r) * mass * (scaleBound * outBound)) ≤ R)
    (hin : ∀ i j, ‖orbitEmbedding τ g (input i j)‖ ≤ inBound) (hinput : inBound ≤ R)
    (hbudget : (Fintype.card Y : ℝ)^2 * v.U * R * v.V + coreBound ≤ budget)
    (hleft : (Fintype.card Y : ℝ) * (v.U * R) ≤ cap)
    (hright : (Fintype.card Y : ℝ) * (R * v.V) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits₀ ≤ entryBound) (hdigits : cap ≤ 2^digits₀)
    (htol : (Fintype.card Y : ℝ) * R * ((Fintype.card Y : ℝ)^(length*s) *
      ((length*s+1 : ℕ) : ℝ) * R^(length*s)) * δ ≤ tolerance),
    RegisterModel v.H v.I H₀ length N s (Fintype.card v.A) digits₀
      (rank + (waveIndices radius).card * (fee + fee)) entryBound budget tolerance
      (Matrix.of fun l k => correctedSite row col r marks (orbitEmbedding τ g) U n hn Ω hτ i
        (chartWords r id (chartSubstitution row col scale idx (shift l k)) (P l k)) y) := by
  filter_upwards [uniformFourPadding hm hdeg hr hlg hk hdim₀ ha₀ hC loss power hloss hlog target
    hc₀ hc hz hz₀ hCz hE] with j₀ price
  intro F Base S V I₀ J₀ Y W _ _ _ _ _ _ _ _ _ _ _ _ _ _
    row col scale idx r marks length s H₀ N radius digits K _ σ x op raw U corr lift deleted q e M P sample
    site letters corr' σ' point actual rc rl Dp₀ δp τ g U' n hn Ω hτ L i y siteLetters
    m ρ P₀ Q ε₀ err cost bound size _ _ S₀ g₀ direction hfour b₀ steps hlocal
  obtain ⟨dim,_,_,priced⟩ := price τ g S₀ g₀ direction hfour hlocal radius digits
  intro scalar out input w c u hu p Bp Rp hBp hwp hcp hlp
    hBD hα ho hi base matrix raw' pairs b coef node op' poly P' rawOp ops shift Mp
  obtain ⟨hden,hpair,v,⟨hh,hU,hUV,hB,hs,he,hshape,hpad⟩,hm,build⟩ := sample site U' n hn Ω hτ i y
    priced scalar out input w c u hu hBp hwp hcp hlp hBD hα ho hi
  refine ⟨hden,hpair,v,hh,hU,hUV,hB,hs,he,hm,hshape,hpad,?_⟩
  intro fee rank digits₀ len hl hfee hlen hc R δ coreBound cap entryBound budget tolerance
  have hpad' : Fintype.card ((v.H × v.A) × v.I) - Fintype.card Y ≤ fee := by
    rw [Fintype.card_prod,Fintype.card_prod,dim]
    exact hpad.trans ((show ⌊((H₀*N^b₀ : ℕ):ℝ) / ρ^3⌋₊ ≤ b by unfold b; omega).trans
      ((Nat.le_mul_of_pos_left _ hlen).trans hfee))
  exact build fee rank digits₀ len hl hfee (fun _ _ _ => hpad') hc R δ coreBound cap entryBound
    budget tolerance hU (hUV ▸ hU)

#print axioms uniformTrimmed
end Q484.Signed
