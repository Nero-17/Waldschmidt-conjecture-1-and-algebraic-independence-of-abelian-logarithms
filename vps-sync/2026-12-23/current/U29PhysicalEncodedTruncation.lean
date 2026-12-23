import U29PairedEncoding
import U29FixedFullError
import U29ActualLaurentNodes
import Q484.ExtensionsFull.Dimensions
import Q484.Quant.DiscWidth

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField IsDedekindDomain Filter
open scoped NumberField Classical
set_option maxHeartbeats 9000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
noncomputable section
open Polynomial Q484.Main Q484.Corners Q484.Stopping
open scoped Matrix.Norms.Operator

theorem u29_physical_encoded_truncation {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
    let U := auxU k₀ (seq j)
    let k := (seq j)^C₀
    let b : ℕ := 2^U
    let t := U^100
    ∀ {F L I H : Type} [Field F] [NumberField F] [Fintype L]
    [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]
    {A ρ rows n N ℓ : ℕ}
    {Aux : Type} [Fintype Aux] (y : ℝ)
    (physical : PhysicalWordSizes (Fintype.card I) Aux H rows N ℓ U y)
    (active : A = uniformActive (N^rows) (Fintype.card I) (U*((waveIndices y).card+1)))
    (core : n = Fintype.card H)
    (hwidth : ρ ≤ ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U : ℝ)^500)⁻¹⌋₊)
    (hn : 0 < n) (hN : 2^ℓ ≤ N) (hgrid : n * N^rows ≤ 2^(U/2))
    (places : Finset (Ideal (𝓞 F)))
    (reps : Ideal (𝓞 F) → L → Finset (F →ₐ[ℚ] ℂ))
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)
    (W : ℝ) (expansion : U29ConjugateExpansion H I A b ρ t places reps Y lift Zpre k W)
    (hT : Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(U^2))
    (q : ℕ) (G : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)
    (hG : ∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ))
    (herr : frob ((identityPower (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t ∘
      streamEntries (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t) - G - Zpre) ≤
      (2:ℝ)^(-((U:ℝ)^380))),
    let good := fun v i σ => σ ∈ reps v i ∪ (reps v i).image conjEmbedding
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n rows N ℓ)
    let Endpt := EndIndex (rows*ℓ) d
    let weight := u29TraceWeight places good lift
    let c := fun z : T => (z.1,z.2.1,conjEmbedding z.2.2)
    ∃ (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
      (change : T → ℕ → Fin 2 → Matrix State State ℂ)
      (right : T → Matrix State Endpt ℂ)
      (left : T → Matrix Endpt State ℂ)
      (P : T → ℕ → Fin 2 → Matrix State (Fin ρ) ℂ)
      (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) State ℂ),
      let M := fun z : T => fun w : Fin (rows*ℓ) → Fin 2 => fun i : ℕ =>
        let b := chainLetter w i
        assignedBlocks (repeatedInput I (blocks z i b)) + P z i b * Q z i b
      (∀ z i b, P z i b * Q z i b = change z i b) ∧
      (∀ z i b a j col, EntryRange k ((2:ℝ)^k + 2) (blocks z i b a j col)) ∧
      (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (P z i b j col)) ∧
      (∀ z i b j col, EntryRange k ((2:ℝ)^k + 2) (Q z i b j col)) ∧
      (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (right z i j)) ∧
      (∀ z i j, EntryRange k ((2:ℝ)^k + 2) (left z i j)) ∧
      (∀ z, EntryRange k ((2:ℝ)^k + 2) (weight z)) ∧
      (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
      (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
      (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
        (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
          (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
            Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
      (∀ z i b a, blocks (c z) i b a = (blocks z i b a).map (starRingEnd ℂ)) ∧
      (∀ z i b, P (c z) i b = (P z i b).map (starRingEnd ℂ)) ∧
      (∀ z i b, Q (c z) i b = (Q z i b).map (starRingEnd ℂ)) ∧
      (∀ z, left (c z) = (left z).map (starRingEnd ℂ)) ∧
      (∀ z, right (c z) = (right z).map (starRingEnd ℂ)) ∧
      (∀ z, weight (c z) = star (weight z)) ∧
      (∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x)) ∧
      ∃ enc : ℂ → GaussianInt[X],
        enc 0 = 0 ∧
        (∀ z n, (enc (star z)).coeff n = star ((enc z).coeff n)) ∧
        (∀ (x : ℝ) n, ((enc (x : ℂ)).coeff n).im = 0) ∧
        (∀ z : ℂ, ‖z‖ ≤ 2^k →
          (enc z).natDegree ≤ b+k+1 ∧
          gaussianMass (enc z) ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
          (∀ n, |((enc z).coeff n).re| ≤ 1 ∧ |((enc z).coeff n).im| ≤ 1) ∧
          ‖z - gaussianEval gaussianPlus b 2 (enc z)‖ ≤ 1/2^b) ∧
        (∀ z, weight z = 0 → enc (weight z) = 0) ∧
        let s := rows*ℓ
        let m := 2*k+5*U+6
        let r := (s+2)*m+5*U+2
        let prec : ℝ := ((b/4 : ℕ) : ℝ)
        let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => enc x * Polynomial.X^b)
        let P' := fun z (i : Fin s) j => (P z i.val j).map enc
        let Q' := fun z (i : Fin s) j => (Q z i.val j).map enc
        let L' := fun z => (left z).map enc
        let R' := fun z => (right z).map enc
        let wt := fun z => enc (weight z)
        let p := fun e : ChainEntries s d t =>
          ∑ z, assignedChain (c' z) (P' z) (Q' z) (wt z) (L' z) (R' z) e
        let shift := t*(b+s*(b+b)+b)+b
        let e := streamEntries s d t
        let ref := identityPower s d t ∘ e
        let supp := fun x => gaussianSupport shift (p x)
        let coeffs := fun x => gaussianRealCoeff shift (p x)
        let mass := fun x => (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2
        let full := fun x => ∑ i ∈ supp (e x), (coeffs (e x) i : ℝ) * (2:ℝ)^i
        let δ := (2:ℝ)^(-((U:ℝ)^380))
        let sharp := (2:ℝ)^(-(b:ℝ) + (seq j:ℝ)^(C₀+4))
        let η := (2:ℝ)^(-prec+t+k+((t:ℝ)+r*t)) +
          (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t
        let cutoff := seq j
        let tail := Real.sqrt ((∑ x, mass (e x)) / ((2:ℝ)^(cutoff+1))^2)
        let Zfinal := fun x => dyadicTrunc (supp (e x)) (coeffs (e x)) cutoff
        (s ≤ U ∧ 0 < d ∧ d ≤ 2^U ∧ Fintype.card State + ρ ≤ 2^(2*U)) ∧
        (∀ x, ∃ z : ℤ, G x = 2^q * (z:ℝ)) ∧
        (∀ x n, ((p x).coeff n).im = 0 ∧
          ∀ a : ℕ, gaussianRealCoeff a (p x) ((n:ℤ)-a) = ((p x).coeff n).re) ∧
        (shift ≤ 2^(2*U) ∧
        (∀ x, (p x).natDegree ≤ 2*shift) ∧
        (∀ x, ∀ i ∈ supp x, -(shift:ℤ) ≤ i ∧ i ≤ shift) ∧
        ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ ∧
        frob (Zpre - u29Full shift (p ∘ e)) ≤ sharp ∧
        frob (Zpre - u29Full shift (p ∘ e)) ≤ η ∧
        ‖realToArray Zpre - realToArray full‖ ≤ sharp ∧
        ‖realToArray Zpre - realToArray full‖ ≤ η ∧
        Real.sqrt ((∑ x, mass x) / ((2:ℝ)^(cutoff+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
        tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
        δ + η + tail ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
        frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
        ∀ x, ∃ z : ℤ, Zfinal x = (z:ℝ) / 2^cutoff) ∧
        let M := fun v => u29M (c' v) (P' v) (Q' v)
        let L := fun v => (L' v).submatrix id (u29Swap I H A)
        let R := fun v => (R' v).submatrix (u29Swap I H A) id
        ∃ w : Fin (2*shift+1) → ℂ, (∀ i, laurentNodes shift i ≠ 0) ∧
          grouped s d t (Zfinal ∘ e.symm) =
            ∑ a : (Fin (2*shift+1) × Bool) × T,
              let z := laurentNodes shift a.1.1
              let f := if a.1.2 then gaussianPlus else gaussianMinus
              (w a.1.1 / 2) • (gaussianEval f b z (wt a.2) •
                chainOutput (t := t) (fun bits i => (M a.2 bits i).map (gaussianEval f (2*b) z))
                  ((R a.2).map (gaussianEval f b z)) ((L a.2).map (gaussianEval f b z))) := by
  filter_upwards [u29_fixed_full_error scale hk₀ C₀,
    u29_actual_laurent_nodes scale hk₀ C₀] with j err nodes
  intro U k b t F L I H fF nf fL fI dI fH dH A ρ rows n N ℓ Aux fAux y
  intro physical active core hwidth hn hN hgrid places reps Y lift Zpre W expansion hT q G hG herr
  intro good T State d Endpt weight c
  obtain ⟨hs,hdpos,hd,_⟩ := disc_width hn hN hgrid
  have packed : PackedWidths A (Fintype.card I) (Fintype.card H) (rows*ℓ) d U := by
    unfold d
    rw [active,core]
    exact packedWidths_of_sizes physical
  have hdim : Fintype.card State + ρ ≤ 2^(2*U) := by
    obtain ⟨_,_,_,_,bound,_⟩ := packed
    simp only [State,Fintype.card_prod,Fintype.card_fin,← Nat.mul_assoc]
    exact (Nat.add_le_add_left hwidth _).trans bound
  refine Exists.imp (fun blocks h₁ => ?_) expansion
  refine Exists.imp (fun change h₂ => ?_) h₁
  refine Exists.imp (fun right h₃ => ?_) h₂
  refine Exists.imp (fun left h₄ => ?_) h₃
  refine Exists.imp (fun P h₅ => ?_) h₄
  refine Exists.imp (fun Q paired => ?_) h₅
  intro M
  obtain ⟨hc,hb,hp,hq,hr,hl,hw,hgood,hbad,hY,hcb,hcp,hcq,hcl,hcr,hcw,hsum,encoded⟩ := paired
  refine ⟨hc,hb,hp,hq,hr,hl,hw,hgood,hbad,hY,hcb,hcp,hcq,hcl,hcr,hcw,hsum,?_⟩
  obtain ⟨enc,hz,hstar,hreal,hquality,hzero,rest⟩ := encoded
  refine ⟨enc,hz,hstar,hreal,hquality,hzero,?_⟩
  have quality : ∀ z : ℂ, ‖z‖ ≤ 2^k →
      (enc z).natDegree ≤ b+k+1 ∧ gaussianMass (enc z) ≤ 2*((b+k+1:ℕ):ℝ) ∧
      ‖z - gaussianEval gaussianPlus b 2 (enc z)‖ ≤ 1/2^b := by
    intro z h
    obtain ⟨a,g,_,e⟩ := hquality z h
    exact ⟨a,g,e⟩
  intro s m r prec cb cp cq cl cr wt pol shift e ref supp coeffs mass full δ sharp η cutoff tail Zfinal
  refine ⟨⟨hs,hdpos,hd,hdim⟩,hG,rest.2,?_,?_⟩
  · exact err (T:=T) (H:=H) (I:=I) (A:=A) (ρ:=ρ) (s:=s) (d:=d)
      (B:=(2:ℝ)^k+2) hs hd hdim hT blocks P Q left right weight hb hp hq hl hr hw
      Zpre hsum enc hz quality G herr
  · exact nodes T H I s d A ρ hs hd hdim hT ((2:ℝ)^k+2)
      blocks P Q left right weight hb hp hq hl hr hw enc hz quality

#print axioms u29_physical_encoded_truncation
end
end Q484.Unnumbered20
