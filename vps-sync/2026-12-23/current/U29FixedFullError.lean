import U29FixedPrecisionPair
import U29FixedMassDegreeApplication
import U29FixedFinalLoss
import U29PaperPrecisionBudget

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

open Filter
noncomputable section

theorem u29_fixed_full_error {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k₀ : ℕ} (hk₀ : 0 < k₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
    let U := auxU k₀ (seq j)
    let k := (seq j)^C₀
    let b : ℕ := 2^U
    let t := U^100
    ∀ {T H I : Type} [Fintype T] [Fintype H] [DecidableEq H]
      [Fintype I] [DecidableEq I] {A ρ s d : ℕ} {B : ℝ}
      (hs : s ≤ U) (hd : d ≤ 2^U)
    (hdim : Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U))
    (hT : Fintype.card T ≤ 2^(U^2))
    (blocks : T → ℕ → Fin 2 → Fin A → Matrix H H ℂ)
    (P : T → ℕ → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) ℂ)
    (Q : T → ℕ → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) ℂ)
    (left : T → Matrix (EndIndex s d) (Fin A × (I × H)) ℂ)
    (right : T → Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (weight : T → ℂ)
    (hb : ∀ z i b a j l, EntryRange k B (blocks z i b a j l))
    (hp : ∀ z i b j l, EntryRange k B (P z i b j l))
    (hq : ∀ z i b j l, EntryRange k B (Q z i b j l))
    (hl : ∀ z i j, EntryRange k B (left z i j))
    (hr : ∀ z i j, EntryRange k B (right z i j))
    (hw : ∀ z, EntryRange k B (weight z))
    (Zpre : StationStreams s d (U^100) → ℝ)
    (hsum :
      let orig := fun z : T => fun w : Fin s → Fin 2 => fun i : ℕ =>
        let letter := chainLetter w i
        assignedBlocks (repeatedInput I (blocks z i letter)) + P z i letter * Q z i letter
      ∀ x : ChainEntries s d (U^100),
        (∑ z, weight z * ∏ i, roundChain (orig z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries s d (U^100)).symm x))
    (F : ℂ → GaussianInt[X]) (hz : F 0 = 0),
    let m := 2*k+5*U+6
    let r := (s+2)*m+5*U+2
    (∀ z : ℂ, ‖z‖ ≤ 2^k →
      (F z).natDegree ≤ b+k+1 ∧ gaussianMass (F z) ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
      ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b) →
    let prec : ℝ := ((b/4 : ℕ) : ℝ)
    let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => F x * Polynomial.X^b)
    let P' := fun z (i : Fin s) j => (P z i.val j).map F
    let Q' := fun z (i : Fin s) j => (Q z i.val j).map F
    let p := fun x : ChainEntries s d t =>
      ∑ z, assignedChain (c' z) (P' z) (Q' z) (F (weight z))
        ((left z).map F) ((right z).map F) x
    let N := t*(b+s*(b+b)+b)+b
    let e := streamEntries s d t
    let ref := identityPower s d t ∘ e
    let supp := fun x => gaussianSupport N (p x)
    let coeffs := fun x => gaussianRealCoeff N (p x)
    let mass := fun x => (∑ i ∈ supp x, |(coeffs x i : ℝ)|)^2
    let full := fun x => ∑ i ∈ supp (e x), (coeffs (e x) i : ℝ) * (2:ℝ)^i
    let δ := (2:ℝ)^(-((U:ℝ)^380))
    let sharp := (2:ℝ)^(-(b:ℝ) + (seq j:ℝ)^(C₀+4))
    let η := (2:ℝ)^(-prec+t+k+((t:ℝ)+r*t)) +
      (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t
    let cutoff := seq j
    let tail := Real.sqrt ((∑ x, mass (e x)) / ((2:ℝ)^(cutoff+1))^2)
    let Zfinal := fun x => dyadicTrunc (supp (e x)) (coeffs (e x)) cutoff
    ∀ G : StationStreams s d t → ℝ, frob (ref - G - Zpre) ≤ δ →
      N ≤ 2^(2*U) ∧
      (∀ x, (p x).natDegree ≤ 2*N) ∧
      (∀ x, ∀ i ∈ supp x, -(N:ℤ) ≤ i ∧ i ≤ N) ∧
      ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ ∧
      frob (Zpre - u29Full N (p ∘ e)) ≤ sharp ∧
      frob (Zpre - u29Full N (p ∘ e)) ≤ η ∧
      ‖realToArray Zpre - realToArray full‖ ≤ sharp ∧
      ‖realToArray Zpre - realToArray full‖ ≤ η ∧
      Real.sqrt ((∑ x, mass x) / ((2:ℝ)^(cutoff+1))^2) ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
      tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
      δ + η + tail ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
      frob (ref - Zfinal - G) ≤ (2:ℝ)^(-((U:ℝ)^350)) ∧
      ∀ x, ∃ z : ℤ, Zfinal x = (z:ℝ) / 2^cutoff := by
  filter_upwards [u29_fixed_precision_pair scale hk₀ C₀,
    u29_fixed_mass_degree_application scale hk₀ C₀,
    u29_paper_precision_budget scale hk₀ C₀,scale.physical_limit hk₀]
    with j pair bounds budget phys
  intro U k b t T H I ft fh dh fi di A ρ s d B hs hd hdim hT
  intro blocks P Q left right weight hb hp hq hl hr hw Zpre hsum F hz m r hF
  intro prec c' P' Q' p N e ref supp coeffs mass full δ sharp η cutoff tail Zfinal G herr
  have hu : 2 ≤ U := le_trans (by decide : 2 ≤ 1024) phys.1
  have growth : U^380 + 2*t + k + r*t + 3 ≤ b/4 := (budget s hs).2
  obtain ⟨strong,weak⟩ := pair (T:=T) (H:=H) (I:=I) (A:=A) (ρ:=ρ) (s:=s) (d:=d)
    (B:=B) hs hd hdim hT blocks P Q left right weight hb hp hq hl hr hw Zpre hsum F hz hF
  obtain ⟨_,_,_,_,_,_,_,_,_,_,radius,degree,tailChain,tailStream⟩ :=
    bounds T H I s d A ρ hs hd hdim hT B blocks P Q left right weight
      hb hp hq hl hr hw F hz hF
  have ht : ‖realToArray ref - realToArray G - realToArray Zpre‖ ≤ δ := by
    rw [← realToArray_sub, ← realToArray_sub, realToArray_norm]
    exact herr
  have hsharp : ‖realToArray Zpre - realToArray full‖ ≤ sharp := by
    rw [← realToArray_sub, realToArray_norm]
    exact strong
  obtain ⟨hweak,total,finalErr,denom⟩ :=
    u29_fixed_final_loss (Ω:=T) U s d k r cutoff hu hT growth p G Zpre ht weak tailChain
  exact ⟨radius,degree,fun x => gaussianSupport_bounds (degree x),ht,strong,weak,
    hsharp,hweak,tailChain,tailStream,total,finalErr,denom⟩

#print axioms u29_fixed_full_error
end
end Q484.Unnumbered20
