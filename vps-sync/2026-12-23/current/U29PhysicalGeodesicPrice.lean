import U29ActualPhysicalTruncation
import U29LaurentImageCost
import Q484Recovery114
import JScaleTargetNetwork
import Q484.Spectral.SampleTraceRound
import Q484.ExtensionsFull.Dimensions

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField
open Q484.Main Q484.Corners Q484.Stopping Q484.Perimeter Q484.OneEquation
open scoped NumberField Classical
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option synthInstance.maxSize 8192
noncomputable section

private theorem u29OriginalSitePrice (extension : atg33Placement25)
    (comparison : atg34Comparison25) {S : Type} [Fintype S] (p : S → ℝ × ℝ)
    (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (M : ℝ)
    (hM : 0 ≤ M)
    (price : ∀ f : ProbeImage, targetImages completeOrdinaryTargetsN6 f →
      f.cost S p D V ≤ M) : geodesicLogBound p D V M := by
  apply (geodesicLogBound_iff p D V hM).mpr
  intro T ht _ q hq
  obtain ⟨f,hf,read⟩ := n50_recovery114_site extension comparison p T ht q hq
  exact read S id D V M (price f hf)

/-- The support, integer coefficients and final array are taken from one
Laurent expansion. Its image cost is read at the original chain sites. -/
theorem u29_physical_geodesic_price (extension : atg33Placement25)
    (comparison : atg34Comparison25) (boundary : ATG58Boundary71Plane25)
    (seq : ℕ → ℕ) (j C₀ U k : ℕ)
    {F L I H : Type} [Field F] [NumberField F] [Fintype L]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    (A ρ : ℕ) {rows n N ℓ : ℕ} {Aux : Type} [Fintype Aux] (y : ℝ)
    (physical : PhysicalWordSizes (Fintype.card I) Aux H rows N ℓ U y)
    (active : A = uniformActive (N^rows) (Fintype.card I) (U*((waveIndices y).card+1)))
    (core : n = Fintype.card H)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹⌋₊)
    (places : Finset (Ideal (𝓞 F))) (cardF cardL : ℕ)
    (hpCard : places.card ≤ Module.finrank ℚ F)
    (hdCard : Module.finrank ℚ F ≤ 2^(cardF * U))
    (hlCard : Fintype.card L ≤ 2^(cardL * U))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F) (W : ℝ) (q : ℕ) :
    let s := rows*ℓ
    let d := Fintype.card (sliceData n rows N ℓ)
    let t := U^100
    let b : ℕ := 2^U
    let e := streamEntries s d t
    let ref := identityPower s d t ∘ e
    let γ := (Real.sqrt (1 + 4 * (((U:ℝ)^20)⁻¹)^2) - 1) / 2
    let original := ∑ l : SharedEdge s t,
      (Real.log (Fintype.card (edgeAlphabet d l)) / Real.log 2) *
        Q484.Tensor.δ (chainPosition s U '' edgeSupport l)
    let M := original - t * γ / 2 + 3 * ((103:ℝ)+cardF+cardL+cardF) * U
    let shift := t*(b+s*(b+b)+b)+b
    let r := (s+2)*(2*k+5*U+6)+5*U+2
    let δ := (2:ℝ)^(-((U:ℝ)^380))
    let sharp := (2:ℝ)^(-(b:ℝ) + (seq j:ℝ)^(C₀+4))
    let η := (2:ℝ)^(-((b/4 : ℕ):ℝ)+t+k+((t:ℝ)+r*t)) +
      (Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)):ℝ)*(1/2^b)*((2:ℝ)^r)^t
    ∀ (Zpre G : StationStreams s d t → ℝ),
      U29PhysicalTruncationData (I:=I) (H:=H) (rows:=rows) (n:=n) (N:=N) (ℓ:=ℓ)
        seq j C₀ U k b t A ρ places reps Y lift Zpre W q G →
      ∃ (supp : ChainEntries s d t → Finset ℤ) (coeffs : ChainEntries s d t → ℤ → ℤ)
        (Zfinal : StationStreams s d t → ℝ),
        let full := fun x => ∑ i ∈ supp (e x), (coeffs (e x) i : ℝ) * (2:ℝ)^i
        let tail := Real.sqrt ((∑ x, (∑ i ∈ supp (e x), |(coeffs (e x) i : ℝ)|)^2) /
          ((2:ℝ)^(seq j+1))^2)
        (∀ x, ∀ i ∈ supp x, -(shift:ℤ) ≤ i ∧ i ≤ shift) ∧
        (∀ x, Zfinal x = dyadicTrunc (supp (e x)) (coeffs (e x)) (seq j)) ∧
        (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
        (∀ x, ∃ z : ℤ, Zfinal x = (z:ℝ)/2^(seq j)) ∧
        ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ ∧
        ‖realToArray Zpre - realToArray full‖ ≤ sharp ∧
        ‖realToArray Zpre - realToArray full‖ ≤ η ∧
        frob (full - Zfinal) ≤ tail ∧
        tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
        δ + η + tail ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
        frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
        0 ≤ M ∧ geodesicLogBound (chainPosition s U) (siteBasis s d t)
          (grouped s d t (Zfinal ∘ e.symm)) M := by
  intro s d t b e ref γ original M shift r δ sharp η Zpre G data
  have packed : PackedWidths A (Fintype.card I) (Fintype.card H) s d U := by
    unfold d s
    rw [active,core]
    exact packedWidths_of_sizes physical
  have hs : 0 < s := physical.2.2.1
  have hu : 40 ≤ U := physical.2.1
  obtain ⟨blocks,change,right,left,P,Q,paired⟩ := data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,encoded⟩ := paired
  obtain ⟨enc,_,_,_,_,_,rest⟩ := encoded
  obtain ⟨sizes,hG,_,errors,nodes⟩ := rest
  obtain ⟨_,_,support,trace,_,_,roundSharp,round,_,cut,combined,total,grid⟩ := errors
  obtain ⟨w,_,hw⟩ := nodes
  let T := ↥places × L × (F →ₐ[ℚ] ℂ)
  let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
  let weight := u29TraceWeight places good lift
  let cb := fun z : T => fun (i : Fin s) j a =>
    (blocks z i.val j a).map (fun x => enc x * Polynomial.X^b)
  let cp := fun z : T => fun (i : Fin s) j => (P z i.val j).map enc
  let cq := fun z : T => fun (i : Fin s) j => (Q z i.val j).map enc
  let cl := fun z : T => (left z).map enc
  let cr := fun z : T => (right z).map enc
  let wt := fun z : T => enc (weight z)
  let pol := fun x : ChainEntries s d t =>
    ∑ z : T, assignedChain (cb z) (cp z) (cq z) (wt z) (cl z) (cr z) x
  let supp := fun x => gaussianSupport shift (pol x)
  let coeffs := fun x => gaussianRealCoeff shift (pol x)
  let Zfinal := fun x => dyadicTrunc (supp (e x)) (coeffs (e x)) (seq j)
  refine ⟨supp,coeffs,Zfinal,?_⟩
  intro full tail
  have trunc : frob (full - Zfinal) ≤ tail :=
    Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ (supp ∘ e) (coeffs ∘ e) (seq j))
  refine ⟨support,fun _ => rfl,hG,grid,trace,roundSharp,round,trunc,cut,combined,total,?_⟩
  obtain ⟨_,_,ord,ext,terminal⟩ := n50_recovery114 extension comparison boundary
  obtain ⟨hM,price⟩ := u29_laurent_image_cost (I:=I) (H:=H) (F:=F) (L:=L)
    places cardF cardL packed hs hu sizes.1 hpCard hdCard hlCard ord ext terminal
    ρ hwidth cb cp cq wt cl cr w (Zfinal ∘ e.symm) hw
  exact ⟨hM,u29OriginalSitePrice extension comparison (chainPosition s U) (siteBasis s d t)
    (grouped s d t (Zfinal ∘ e.symm)) M hM price⟩

#print axioms u29_physical_geodesic_price
end
end Q484.Unnumbered20
