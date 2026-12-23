import U29OriginalChainNorm
import U29FixedEndpointWeights
import U29RoundingOperatorBudget
import U29FixedDigitStations
import U29FixedUntruncatedError
import Q484.Tensor.PhysicalLossBudget

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Q484.Scales
open Q484.Local Q484.Division Q484.Compression Q484.MovingCompare NumberField Polynomial
open scoped NumberField Classical Matrix.Norms.Operator
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
noncomputable section

/-- A fixed digit map on all original arrays, with variable scalar error budgets. -/
theorem u29_fixed_operator_at_precision {T H I : Type} [Fintype T] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {A ρ k U s d : ℕ} {B : ℝ}
    (hU : 1024 ≤ U) (hs : s ≤ U) (hd : d ≤ 2^U)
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
    (F : ℂ → GaussianInt[X]) (hz : F 0 = 0) :
    let b : ℕ := 2^U
    let t := U^100
    let m := 2*k+5*U+6
    let r := (s+2)*m+5*U+2
    (∀ z : ℂ, ‖z‖ ≤ 2^k →
      (F z).natDegree ≤ b+k+1 ∧ gaussianMass (F z) ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
      ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b) →
    ∀ (bits : ℕ) (prec M a δ : ℝ),
    0 ≤ M → 0 ≤ prec →
    (Fintype.card (Fin A × (I × H)):ℝ)*((2:ℝ)^k+1/2^b) ≤ M →
    (2:ℝ)^k+1/2^b ≤ M →
    (Fintype.card (Fin A × (I × H)):ℝ) *
      (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k) ≤ M →
    0 ≤ a → 1/(2:ℝ)^b ≤ a → assignedDigitError ρ b k ≤ a →
    (Fintype.card (Fin A × (I × H)):ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)) →
    a ≤ (2:ℝ)^(-(bits:ℝ)) → 0 ≤ δ →
    ((s:ℝ)+2)*M^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ →
    Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-prec) →
    let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => F x * Polynomial.X^b)
    let P' := fun z (i : Fin s) j => (P z i.val j).map F
    let Q' := fun z (i : Fin s) j => (Q z i.val j).map F
    let p := fun x : ChainEntries s d t =>
      ∑ z, assignedChain (c' z) (P' z) (Q' z) (F (weight z))
        ((left z).map F) ((right z).map F) x
    let N := t*(b+s*(b+b)+b)+b
    frob (Zpre - u29Full N (p ∘ streamEntries s d t)) ≤
      (2:ℝ)^(-prec+(t:ℝ)+k+((t:ℝ)+(r:ℝ)*t)) +
        (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t := by
  intro b t m r hF bits prec M a δ hm hprec hleft hright hstep ha he haS hwM hu hδ hbudget hentry
  intro c' P' Q' p N
  let orig := fun z : T => fun w : Fin s → Fin 2 => fun i : ℕ =>
    let letter := chainLetter w i
    assignedBlocks (repeatedInput I (blocks z i letter)) + P z i letter * Q z i letter
  let station := fun z => assignedStation (c' z) (P' z) (Q' z)
  have endpoints := fun z => u29FixedEndpointWeights (left z) (right z) (weight z)
    b k t F hz hF (fun i j => (hl z i j).2) (fun i j => (hr z i j).2) (hw z).2
  have hcard : (Fintype.card T : ℝ) ≤ (2:ℝ)^(t:ℝ) := by
    rw [Real.rpow_natCast]
    have hsmall : U^2 ≤ t := Nat.pow_le_pow_right (by omega : 0 < U) (by decide : 2 ≤ 100)
    have hc : Fintype.card T ≤ 2^t :=
      hT.trans (Nat.pow_le_pow_right (by decide) hsmall)
    exact_mod_cast hc
  have hweight : ∀ z, ‖weight z‖ ≤ (2:ℝ)^(k:ℝ) := by
    intro z
    rw [Real.rpow_natCast]
    exact (hw z).2
  have hloss : (t:ℝ)*((2:ℝ)^r)^(t-1) ≤ (2:ℝ)^((t:ℝ)+(r:ℝ)*t) :=
    physicalHH (t:=t) (B:=(2:ℝ)^r) (W:=r) (L:=t) (by positivity) le_rfl (Nat.lt_two_pow_self (n:=t)).le
  have houter : ∀ z, ‖weight z - gaussianEval gaussianPlus N 2 (F (weight z)) *
      (2:ℂ)^(t*(b+s*(b+b)+b))‖ ≤ 1/2^b :=
    fun z => (endpoints z).2.2.2.2.2.1
  have hnorm := u29OriginalChainNorm hU hs hd hdim blocks P Q left right hb hp hq hl hr
  refine u29_fixed_untruncated_error (s:=s) (d:=d) (t:=t) N b bits le_rfl
    orig left right weight station (fun z => (left z).map F) (fun z => (right z).map F)
    (fun z => F (weight z)) Zpre M a δ ((2:ℝ)^r) prec (t:ℝ) (k:ℝ) ((t:ℝ)+(r:ℝ)*t)
    hm ha hδ hprec hwM hu hbudget hentry hweight hcard hloss houter hnorm hsum ?_ ?_
  · intro z j
    obtain ⟨hl₀,hr₀,el,er⟩ := (endpoints z).2.2.2.2.1 j
    exact ⟨hl₀.trans hleft,hr₀.trans hright,fun x y => (el x y).trans he,
      fun x y => (er x y).trans he⟩
  · intro z w n hn
    let c₀ := fun i : Fin s => blocks z i.val
    let p₀ := fun i : Fin s => P z i.val
    let q₀ := fun i : Fin s => Q z i.val
    have digit := u29_fixed_digit_stations c₀ p₀ q₀ b k
      (fun i j l x y => (hb z i.val j l x y).2)
      (fun i j x y => (hp z i.val j x y).2)
      (fun i j x y => (hq z i.val j x y).2) F hF
    obtain ⟨hsrc,hpoly,herr,_⟩ := digit.2.2.2.2 w n hn
    have horig : orig z w n = assignedComplex c₀ p₀ q₀ w n := by
      simp only [orig, chainLetter, assignedComplex, stationAtBit, dif_pos hn, c₀, p₀, q₀]
    rw [horig]
    exact ⟨hsrc.trans hstep,hpoly.trans hstep,fun x y => (herr x y).trans haS⟩

/-- The local growth inequality supplies all operator and precision estimates. -/
theorem u29_fixed_operator_application {T H I : Type} [Fintype T] [Fintype H] [DecidableEq H]
    [Fintype I] [DecidableEq I] {A ρ k U s d : ℕ} {B : ℝ}
    (hU : 1024 ≤ U) (hs : s ≤ U) (hd : d ≤ 2^U)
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
    (F : ℂ → GaussianInt[X]) (hz : F 0 = 0) :
    let b : ℕ := 2^U
    let t := U^100
    let m := 2*k+5*U+6
    let r := (s+2)*m+5*U+2
    (∀ z : ℂ, ‖z‖ ≤ 2^k →
      (F z).natDegree ≤ b+k+1 ∧ gaussianMass (F z) ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
      ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b) →
    16*(k+5*U+10+(s+2)*(m+1)) ≤ b →
    let prec : ℝ := ((b/4 : ℕ) : ℝ)
    let c' := fun z (i : Fin s) j a => (blocks z i.val j a).map (fun x => F x * Polynomial.X^b)
    let P' := fun z (i : Fin s) j => (P z i.val j).map F
    let Q' := fun z (i : Fin s) j => (Q z i.val j).map F
    let p := fun x : ChainEntries s d t =>
      ∑ z, assignedChain (c' z) (P' z) (Q' z) (F (weight z))
        ((left z).map F) ((right z).map F) x
    let N := t*(b+s*(b+b)+b)+b
    frob (Zpre - u29Full N (p ∘ streamEntries s d t)) ≤
      (2:ℝ)^(-prec+(t:ℝ)+k+((t:ℝ)+(r:ℝ)*t)) +
        (Fintype.card T:ℝ)*(1/2^b)*((2:ℝ)^r)^t := by
  intro b t m r hF growth prec
  obtain ⟨hm,hprec,hleft,hright,hstep,ha,he,haS,hwM,hu,hδ,hbudget,hentry⟩ :=
    u29_rounding_operator_budget (Fin A × (I × H)) U s d ρ k hU hs hd hdim growth
  exact u29_fixed_operator_at_precision hU hs hd hdim hT blocks P Q left right weight
    hb hp hq hl hr hw Zpre hsum F hz hF (b/2) prec ((2:ℝ)^m)
    ((2:ℝ)^(k+2*U+3)/2^b) ((2:ℝ)^(-prec-5*U))
    hm hprec hleft hright hstep ha he haS hwM hu hδ hbudget hentry

#print axioms u29_fixed_operator_at_precision
#print axioms u29_fixed_operator_application
end
end Q484.Unnumbered20

