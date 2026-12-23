import U29UntruncatedTraceError
import U29ActualTruncationBudget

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
open Filter

private theorem u29_margin (b k : ℕ) {x B : ℝ}
    (h : x + 2 / (2:ℝ)^b ≤ B) (he : B = (2:ℝ)^k) :
    x + 2 / (2:ℝ)^k ≤ B + 2 ∧ x ≤ (2:ℝ)^k := by
  have hx : x ≤ B := (le_add_of_nonneg_right (by positivity)).trans h
  exact ⟨add_le_add hx (div_le_self (by norm_num) (one_le_pow₀ (by norm_num))), hx.trans_eq he⟩

/-- Only the range certificate changes. The same matrices, good-place
readout, and weighted trace equality pass through unchanged. -/
private theorem u29_change_range
    {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A digits ρ t : ℕ) (B cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)
    (k : ℕ) (he : B = (2:ℝ)^k)
    (h : U29TraceBlocks H I A digits ρ t B cap places good Y lift Zpre) :
    U29TraceBlocks H I A k ρ t (B+2) cap places good Y lift Zpre := by
  have transfer (x : ℂ) (hx : EntryRange digits B x) : EntryRange k (B+2) x :=
    u29_margin digits k hx.1 he
  obtain ⟨c,g,r,l,hc,hg,hm,hr,hl,read,hv⟩ := h
  exact ⟨c,g,r,l,fun z i b a j u => transfer _ (hc z i b a j u),hg,hm,
    fun z i j => transfer _ (hr z i j),fun z i j => transfer _ (hl z i j),read,hv⟩

/-- Lines 4780–4805. The same six polynomial families, with b fractional
bits and magnitude exponent k, supply both estimates. The cutoff charge
is outside the operator hypotheses of the untruncated estimate. -/
theorem u29_common_rounding_tail {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {a₀ : ℕ} (ha₀ : 0 < a₀) (C₀ : ℕ) :
    ∀ᶠ j in atTop,
    let U := auxU a₀ (seq j)
    let k := (seq j)^C₀
    let b : ℕ := 2^U
    let B := (2:ℝ)^k
    ∀ {F L : Type} [Field F] [NumberField F] [Fintype L]
    (H I : Type) [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {n rows N ℓ : ℕ} (A ρ t : ℕ) (cap : ℝ)
    (places : Finset (Ideal (𝓞 F)))
    (good : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → Prop)
    [∀ v i, DecidablePred (good v i)]
    (Y : Ideal (𝓞 F) → L → (F →ₐ[ℚ] ℂ) → SliceArray n rows N ℓ ℂ)
    (lift : Ideal (𝓞 F) → L → F)
    (Zpre : StationStreams (rows*ℓ) (Fintype.card (sliceData n rows N ℓ)) t → ℝ)
    (W : ℝ) (N₀ : ℕ),
    rows*ℓ ≤ U → Fintype.card (sliceData n rows N ℓ) ≤ 2^U → t = U^100 →
    Fintype.card (Fin A × (I × H)) + ρ ≤ 2^(2*U) →
    Fintype.card (↥places × L × (F →ₐ[ℚ] ℂ)) ≤ 2^(U^2) →
    k ≤ 2^(2*U^2) → N₀ ≤ 2^(2*U^2) →
    t*(b+(rows*ℓ)*(b+b)+b)+b ≤ N₀ →
    1 ≤ cap → cap + 2 / (2:ℝ)^b ≤ B → W + 2 / (2:ℝ)^b ≤ B →
    (∀ v ∈ places, ∀ i, ∀ σ ∈ Finset.univ.filter (good v i), ‖σ (lift v i)‖ ≤ W) →
    U29TraceBlocks H I A b ρ t B cap places good Y lift Zpre →
    let T := ↥places × L × (F →ₐ[ℚ] ℂ)
    let State := Fin A × (I × H)
    let d := Fintype.card (sliceData n rows N ℓ)
    let Endpt := EndIndex (rows*ℓ) d
    let weight := u29TraceWeight places good lift
    let s := rows*ℓ
    let shift := t*(b+s*(b+b)+b)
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
      (∀ z i b a j col, EntryRange k (B+2) (blocks z i b a j col)) ∧
      (∀ z i b j col, EntryRange k (B+2) (P z i b j col)) ∧
      (∀ z i b j col, EntryRange k (B+2) (Q z i b j col)) ∧
      (∀ z i j, EntryRange k (B+2) (right z i j)) ∧
      (∀ z i j, EntryRange k (B+2) (left z i j)) ∧
      (∀ z, EntryRange k (B+2) (weight z)) ∧
      (∀ z : T, good z.1.val z.2.1 z.2.2 → ‖weight z‖ ≤ W) ∧
      (∀ z : T, ¬good z.1.val z.2.1 z.2.2 → weight z = 0) ∧
      (∀ z : T, ∀ j : SliceSlot n rows N ℓ, good z.1.val z.2.1 z.2.2 →
        (left z * gaugeProduct (M z (sliceWord n rows N ℓ j)) (rows*ℓ) * right z)
          (sliceOutput n rows N ℓ j) (sliceInput n rows N ℓ j) =
            Y z.1.val z.2.1 z.2.2 j.1 j.2) ∧
      (∀ x : ChainEntries (rows*ℓ) d t,
        (∑ z : T, weight z * ∏ i, roundChain (M z) (left z) (right z) (x i)) =
          traceVector Zpre ((streamEntries (rows*ℓ) d t).symm x)) ∧
      ∃ (c' : T → Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P' : T → Fin s → Fin 2 → Matrix State (Fin ρ) GaussianInt[X])
        (Q' : T → Fin s → Fin 2 → Matrix (Fin ρ) State GaussianInt[X])
        (L' : T → Matrix (EndIndex s d) State GaussianInt[X])
        (R' : T → Matrix State (EndIndex s d) GaussianInt[X])
        (q : T → GaussianInt[X]),
        (∀ z (w : Fin s → Fin 2) n, ∀ hn : n < s,
          let U := assignedBlocks (repeatedInput I (blocks z n (w ⟨n,hn⟩))) +
            change z n (w ⟨n,hn⟩)
          let S := assignedStation (c' z) (P' z) (Q' z) w n
          let V := S.map (gaussianEval gaussianPlus (b+b) 2)
          let M := (Fintype.card State : ℝ) *
            (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k)
          ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧
          (∀ i j, ‖U i j - V i j‖ ≤ assignedDigitError ρ b k) ∧
          entryDegreeLE S ((b+k+1)+(b+k+1)) ∧
          ∀ i j, gaussianMass (S i j) ≤ assignedDigitMass ρ b k) ∧
        (∀ z, entryDegreeLE (L' z) (b+k+1)) ∧
        (∀ z, entryDegreeLE (R' z) (b+k+1)) ∧
        (∀ z i j, gaussianMass (L' z i j) ≤ 2*((b+k+1 : ℕ) : ℝ)) ∧
        (∀ z i j, gaussianMass (R' z i j) ≤ 2*((b+k+1 : ℕ) : ℝ)) ∧
        (∀ z (x : Entry s d),
          ‖assignedLeft (left z) x‖ ≤ Fintype.card State * ((2:ℝ)^k + 1/2^b) ∧
          ‖assignedCol (R' z) b x‖ ≤ (2:ℝ)^k + 1/2^b ∧
          (∀ i j, ‖assignedLeft (left z) x i j - assignedRow (L' z) b x i j‖ ≤ 1/2^b) ∧
          (∀ i j, ‖assignedRight (right z) x i j - assignedCol (R' z) b x i j‖ ≤ 1/2^b)) ∧
        (∀ z, ‖weight z - gaussianEval gaussianPlus N₀ 2 (q z) * (2:ℂ)^shift‖ ≤ 1/2^b) ∧
        (∀ z, (q z).natDegree ≤ N₀-shift+k+1) ∧
        (∀ z, gaussianMass (q z) ≤ 2*((N₀-shift+k+1 : ℕ) : ℝ)) ∧
        (∀ z, weight z = 0 → q z = 0) ∧
        (∀ j : ChainEntries s d t,
          gaussianMass (∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) j) ≤
            assignedMassBound (fun _ : T => A) (fun _ => I) (fun _ => H) (fun _ => ρ)
              s t (fun _ => b) (fun _ => k) (fun _ => 2*((N₀-shift+k+1 : ℕ) : ℝ))) ∧
        let poly := fun e : ChainEntries s d t =>
          ∑ z, assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) e
        let supp := fun e => gaussianSupport N₀ (poly e)
        let coeffs := fun e => gaussianRealCoeff N₀ (poly e)
        let tail := Real.sqrt ((∑ e, (∑ i ∈ supp e, |(coeffs e i : ℝ)|)^2) /
          (2^(seq j+1))^2)
        Real.sqrt (∑ e, ((∑ i ∈ supp e, (coeffs e i : ℝ) * (2:ℝ)^i) -
          dyadicTrunc (supp e) (coeffs e) (seq j))^2) ≤ tail ∧
        tail ≤ (2:ℝ)^(-((U:ℝ)^380)-2) ∧
        ∀ (bits : ℕ) (M₀ R₀ prec D E H₀ a δ : ℝ),
          0 ≤ M₀ → 0 ≤ prec →
          (∀ z, arrayNorm (roundChain (M z) (left z) (right z)) + 1 ≤ R₀) →
          (∀ z, ‖weight z‖ ≤ (2:ℝ)^E) →
          (Fintype.card T:ℝ) ≤ (2:ℝ)^D → (t:ℝ)*R₀^(t-1) ≤ (2:ℝ)^H₀ →
          (Fintype.card State:ℝ)*((2:ℝ)^k+1/2^b) ≤ M₀ →
          (2:ℝ)^k+1/2^b ≤ M₀ →
          (Fintype.card State:ℝ) *
            (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k) ≤ M₀ →
          0 ≤ a → 1/(2:ℝ)^b ≤ a → assignedDigitError ρ b k ≤ a →
          (Fintype.card State:ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)) →
          a ≤ (2:ℝ)^(-(bits:ℝ)) → 0 ≤ δ →
          ((s:ℝ)+2)*M₀^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ →
          Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-prec) →
          let p := fun x : StationStreams s d t => ∑ z : T,
            assignedChain (c' z) (P' z) (Q' z) (q z) (L' z) (R' z) (streamEntries s d t x)
          frob (Zpre - u29Full N₀ p) ≤
            (2:ℝ)^(-prec+D+E+H₀) + (Fintype.card T:ℝ)*(1/2^b)*R₀^t := by
  filter_upwards [scale.physical_limit ha₀] with j lim
  intro U k b B F L instF nf instL H I ftH deH ftI deI n rows N ℓ A ρ t cap
    places good dec Y lift Zpre W N₀ hs hd ht width choices hk hn hN hcap hB hWB hw h
    T State d Endpt weight s shift
  have hc := u29_margin b k hB (show B = (2:ℝ)^k from rfl)
  have hw' := u29_margin b k hWB (show B = (2:ℝ)^k from rfl)
  have hsmall := u29_change_range H I A b ρ t B cap places good Y lift Zpre k rfl h
  obtain ⟨blocks,change,right,left,P,Q,hPQ,hc₁,hP,hQ,hr,hl,hwt,hgood,hbad,hread,hsum,
    c',P',Q',L',R',q,hst,dl,dr,ml,mr,ep,err,dq,mq,hzero,mass,full⟩ :=
    u29_untruncated_trace_error H I A k ρ t (B+2) cap places good Y lift Zpre W b N₀
      hN hcap hc.1 hc.2 hw'.1 hw'.2 hw hsmall
  refine ⟨blocks,change,right,left,P,Q,?_⟩
  intro M
  refine ⟨hPQ,hc₁,hP,hQ,hr,hl,hwt,hgood,hbad,hread,hsum,
    c',P',Q',L',R',q,hst,dl,dr,ml,mr,ep,err,dq,mq,hzero,mass,?_⟩
  intro poly supp coeffs tail
  refine ⟨Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ supp coeffs (seq j)),?_,full⟩
  have hu : 1024 ≤ U := lim.1
  have hsize : U^500 ≤ seq j := lim.2.1
  have hsq : U ≤ U^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have widen : (2:ℕ)^(2*U) ≤ 2^(2*U^2) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 hsq)
  have hwidth : Fintype.card (Fin A × (I × H)) ≤ 2^(2*U^2) :=
    (Nat.le_add_right _ _).trans (width.trans widen)
  have hρ : ρ ≤ 2^(2*U^2) := (Nat.le_add_left _ _).trans (width.trans widen)
  have hT : Fintype.card T ≤ 2^(2*U^2) :=
    choices.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : b ≤ 2^(2*U^2) := by
    change (2:ℕ)^U ≤ _
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have cut : 5*U*t + 2*(2*U^2) + 6 + (5*(2*U^2)+6)*(s+2)*t + U^380 ≤ seq j := by
    rw [ht]
    have pos : 0 < 4*U^102 := by
      have : 0 < U := by omega
      positivity
    exact (Nat.le_mul_of_pos_right _ pos).trans (physical_cut hu hs hsize)
  have bound := physicalMass (fun _ : T => ρ) (L := 2*U^2) (J := 5*U*t) (s := s) (t := t) (U := U)
    hT hwidth (fun _ => hρ) hn hb hk (physicalChainCard t hs hd) cut
  exact (gaussianMass_truncation poly N₀ (seq j) _
    (fun e => (gaussianReal_mass N₀ (poly e)).trans (mass e))).trans bound

#print axioms u29_common_rounding_tail
end
end Q484.Unnumbered20
