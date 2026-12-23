import U29SharpRoundingBudget
import U29SharpLossGrowth
import U29PaperPrecisionBudget
import U29FixedOperatorApplication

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

theorem u29_fixed_precision_pair {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
    let err := frob (Zpre - u29Full N (p ∘ streamEntries s d t))
    err ≤ (2:ℝ)^(-(b:ℝ) + (seq j : ℝ)^(C₀+4)) ∧
    err ≤ (2:ℝ)^(-prec+(t:ℝ)+k+((t:ℝ)+(r:ℝ)*t)) +
      (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t := by
  filter_upwards [scale.physical_limit hk₀, u29_sharp_loss_growth scale hk₀ C₀,
    u29_paper_precision_budget scale hk₀ C₀] with j phys sharp paper
  intro U k b t T H I _ _ _ _ _ A ρ s d B hs hd hdim hT
  intro blocks P Q left right weight hb hp hq hl hr hw Zpre hsum F hz m r hF
  intro prec c' P' Q' p N err
  have hU : 1024 ≤ U := phys.1
  constructor
  · let L := 3*U+1
    let C := k+4*U+6+5*U+L+(2*k+2*L+5)*(s+1)
    have hcert : C+2*t+k+r*t+1 ≤ (seq j)^(C₀+4) ∧ (seq j)^(C₀+4) ≤ b :=
      sharp s hs
    have hC : C ≤ b := by
      have cap := hcert.1.trans hcert.2
      omega
    have hreal : (C:ℝ)+2*(t:ℝ)+k+(r:ℝ)*t+1 ≤ (seq j:ℝ)^(C₀+4) := by
      exact_mod_cast hcert.1
    let bits := b-(k+4*U+6)
    let sharpPrec := b-C
    let a := (2:ℝ)^(-((bits:ℝ)+((2*U:ℕ):ℝ)))
    let δ := (2:ℝ)^(-((sharpPrec:ℝ)+((5*U:ℕ):ℝ)))
    obtain ⟨hm,hp0,hleft,hright,hstep,ha,he,haS,hwM,hu,hδ,hbudget,hentry,_,_,total⟩ :=
      u29_sharp_rounding_budget (Fin A × (I × H)) T U s d ρ k hU hs hd hdim hT hC
    refine le_trans ?_ (le_trans total ?_)
    · exact u29_fixed_operator_at_precision hU hs hd hdim hT blocks P Q left right weight
        hb hp hq hl hr hw Zpre hsum F hz hF bits (sharpPrec:ℝ) ((2:ℝ)^m) a δ
        hm hp0 hleft hright hstep ha he haS hwM hu hδ hbudget hentry
    · apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      linarith only [hreal]
  · have budget : 16*(k+5*U+10+(s+2)*(m+1)+U^2+t*(r+1)+U^380+10) ≤ b :=
      (paper s hs).1
    have growth : 16*(k+5*U+10+(s+2)*(m+1)) ≤ b := by omega
    exact u29_fixed_operator_application hU hs hd hdim hT blocks P Q left right weight
      hb hp hq hl hr hw Zpre hsum F hz hF growth

#print axioms u29_fixed_precision_pair
end
end Q484.Unnumbered20
