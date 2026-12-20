import Q484.SignedFull.SinglePaidSameIndex35
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

variable {F : Type} [Field F]


variable {r d : ℕ}
open Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
open Filter Q484.Signed
private theorem applyPaidEvidence36 {P Q : Prop} (step : P → Q) (paid : P) : Q :=
  step paid

theorem singlePaidApplied36 [NumberField F] {Vars : Type}
    {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    {b₀ : ℕ} (hb : 0 < b₀) (functional : (Fin (2*r) → Col I (PairIndex I)) → ℚ) :
    ∀ᶠ l : ℕ in atTop, ∀ {L j m : ℕ} [NeZero (m^(2*r))] [Nonempty (Fin ⌈(X m)^3⌉₊)],
    ∀ {E : ℝ} {D : ℕ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ}
    {τ : F →+* ℂ}
    {χ : (Multiplicative (Fin d → ZMod (m^(2*r)))) → (Multiplicative (Fin d → ZMod (m^(2*r)))) →* Fˣ}
    {h₀ : (Fin (2*r) → Fin d) → F} {ζ : F}
    {d₀ : ℕ}
    (ix : Fin d₀ ≃ Col I (PairIndex I)) (single : Fin d ≃ SingleCol I (PairIndex I))
    (rr : I → ZMod (m^(2*r)) × ZMod (m^(2*r))) (cc : PairIndex I → ZMod (m^(2*r)))
    (ff : (I → ZMod (m^(2*r)) × ZMod (m^(2*r))) → PairIndex I → ZMod (m^(2*r)))
    (hf : ∀ a b, ff (a+b) = ff a + ff b)
    (sh : Equiv.Perm (Fin d → ZMod (m^(2*r))))
    (hs : ∀ y, Multiplicative.ofAdd (sh y ∘ single.symm ∘ collapseCol ∘ ix) =
      rankArchShift ix rr cc (fun _ a _ => ff a)
        (Multiplicative.ofAdd (y ∘ single.symm ∘ collapseCol ∘ ix)))
    (hv : ∀ x y, (χ x y : F) = ζ ^ (dotProduct x.toAdd y.toAdd).val)
    (op : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (MvPolynomial Vars F)) (y : Vars → F)
    (row col : (PairIndex I) → I) (p : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (a : MarkIndex I (PairIndex I) → ℤ)
    {K₁ : Type} [Field K₁] [CharZero K₁] (σ : K₁ →ₐ[ℚ] ℂ)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (n : ℂ) (hn : n ≠ 0) (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (hτ : U.det ≠ 0) (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (x : MarkParam I (PairIndex I) → Fin L) (ω : ℂ)
    (z : SingleCol I (PairIndex I) → ℂ)
    (ε : ℕ → ℝ) (hp : 0 < ε j),
    let h := pureCoordinates (2*r) z
    let H := cutoff b₀ l
    let original := stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (diagonalTensor ℂ (2*r) h) H ε j
    equationSpace ℚ (stageForms (symmetryForms (Col I (PairIndex I)) (2*r)) (diagonalTensor ℂ (2*r) h) H ε (j+1)) = equationSpace ℚ original →
    equationSpace ℚ original ⊓ LinearMap.ker (rationalFunctional ℚ functional) < equationSpace ℚ original →
    (∀ (T : Submodule ℚ ((Fin (2*r) → Fin d) → ℚ)),
      (∀ w ∈ equationSpace ℚ original ⊓ LinearMap.ker (rationalFunctional ℚ functional),
        (fun u => w (selectCol ∘ single ∘ u)) ∈ T) →
      ∀ y : MarkParam I (PairIndex I) → Fin L, ∀ direction : (Fin (2*r) → Fin d) → ℂ,
        U.det^(2*r) • direction = gridTensor row col r U p a (some y) ∘ (fun u => selectCol ∘ single ∘ u) →
        Metric.infDist (WithLp.toLp 2 ((ω^(2*r)) • direction) : EuclideanSpace ℂ (Fin (2*r) → Fin d))
          (complexSpace T : Set _) ≤ (2:ℝ)^(-((m:ℝ)^4))) →
    2 ≤ Module.finrank ℚ (equationSpace ℚ original) →
    let forms := singlePullForms28 (2*r) original
    let scalar := fun _ : Fin (2*r) => (Sum.inl () : SingleCol I (PairIndex I))
    ∀ (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime] (q : ℕ),
    D ≤ ∏ p ∈ pool, p →
    ∀ (prime stage : ℕ), m = sampledIndex forms pool q →
    ConditionedAt scalar h forms pool prime (2*r) stage q →
    let coeff := fun w : Fin (2*r) → Col I (PairIndex I) => σ (MvPolynomial.eval (fun t => gridNode K₁ (x t)) (coefficients row col r p a K₁ w))
    let b := (2:ℝ)^Scales.count b₀ l j
    ∀ (model : LocalModel D E target power K Cside C g (globalFullTransform (fun _ : Fin (2*r) =>
          ω • ((singleMatrix (markedIncrementMatrix row col (fullPoint a (some x)) n hn Ω U hτ)).submatrix single single)ᵀ)
          (fun v => coeff (selectCol ∘ single ∘ v))) τ divisionQ (fun _ => χ) h₀ ζ
      (fun rowIdx u => (op rowIdx u).map (MvPolynomial.eval y)))
    (w : (Fin (2*r) → Fin d) → MvPolynomial Vars F) (hw : ∀ i, MvPolynomial.eval y (w i) = h₀ i)
    {c s₀ deleted : ℕ} (hR : 0 < smoothR m)
    (hc : 2+2*(c:ℝ)+4*(s₀:ℝ) ≤ smoothR m)
    (T : Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (ht : ((1-T).rank:ℝ)*(smoothR m)^31 ≤ (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(s₀:ℝ)))
    (hd : (deleted:ℝ)*(smoothR m)^31 ≤ Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (mask : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Finset (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))))
    (hbad : ∀ rowIdx u, (mask rowIdx u).card ≤ deleted)
    (lift : (Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → BoundedFrequency d m → Matrix (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))) F)
    (hl : ∀ rowIdx u, ((lift rowIdx u).rank:ℝ)*(smoothR m)^31 ≤ (deleted:ℝ)*(smoothR m)^31 +
      (Fintype.card (JetIndex d (jetOrder m) × (Multiplicative (Fin d → ZMod (m^(2*r))))):ℝ)*(2*(c:ℝ)+2*(s₀:ℝ)))
    (hk : 0 < (2*r))
    (idx : Fin ((2*r)*(⌈(X m)^3⌉₊*d)) ≃ Fin (2*r) × (Fin ⌈(X m)^3⌉₊) × Fin d)

    (hχ : Function.Injective χ),
    ∀ (hq : q ∣ m^(2*r)) (hdiv : ∀ p : ↥pool, p.val ∣ m^(2*r))
      (B : ∀ p : ↥pool, Submodule (ZMod p.val) ((Fin (2*r) → SingleCol I (PairIndex I)) → ZMod p.val)),
      (∀ p : ↥pool, IsCompl (reducedEquationLattice p.val forms) (B p)) →
      let S := (samplingSubgroup scalar pool hq hdiv B).map
        (permute (Equiv.arrowCongr (Equiv.refl (Fin (2*r))) single) (m^(2*r))).toAddMonoidHom
      S.index = m ∧ m = sampledIndex original pool q ∧
    let D₁ := (singleShiftUnit23 ix single rr cc ff hf sh hs).choose
    let shift : Equiv.Perm (Multiplicative (Fin d → ZMod (m^(2*r)))) := ⟨fun y => Multiplicative.ofAdd (sh y.toAdd),
      fun y => Multiplicative.ofAdd (sh.symm y.toAdd), fun y => by simp, fun y => by simp⟩
    let perm := Equiv.prodCongr (Equiv.refl (JetIndex d (jetOrder m))) shift
    let P₁ := ↥((fullSelectionIndices (Fin (2*r)) ((Fin ⌈(X m)^3⌉₊) × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin (2*r) → (Fin ⌈(X m)^3⌉₊))
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let H := Fintype.card (JetIndex (fullᶜ).card J × (((P₁ → ZMod (m^(2*r))) ×
      ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m))) × (Fin ((2*r)*(⌈(X m)^3⌉₊*d)) → Fin (m^(2*r)))))
    let P := allowedLabels (Fin ⌈(X m)^3⌉₊) (S : Set ((Fin (2*r) → Fin d) → ZMod (m^(2*r))))
    let I := Subtype P × ((RetainedBox full m J × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → (Multiplicative (Fin d → ZMod (m^(2*r)))))) × ((Fin (2*r) × (Fin ⌈(X m)^3⌉₊)) → JetIndex d (jetOrder m)))
    let new := fun rowIdx u => eraseRows (mask rowIdx u) (waveShear perm (op rowIdx u)) * (waveShear perm T).map (MvPolynomial.C : F →+* MvPolynomial Vars F) +
      (lift rowIdx u).map MvPolynomial.C
    ∃ (g₀ : (Matrix (Fin d) (Fin d) (ZMod (m^(2*r))))ˣ) (direction : (Fin (2*r) → Fin d) → ℂ),
      Four (relabelGroup g₀ S) (D:ℝ) b m direction ∧
      LocalizedLetters D E target power (K+1) Cside C S g₀ direction τ I
      (fun a => (modelReplacement P full m J (jetOrder m) new w (fun _ => χ) ζ divisionQ a).map (MvPolynomial.eval y))
      H (d^(2*r)*full.card) (m^(2*r)) (gridS (2*r) m) := by
  filter_upwards [singlePullSameIndex34 (d:=d) hb functional] with l hsamp
  run_tac do dbg_trace "LP_TACTIC 115"
  intro L j m nz ne E D target power K Cside C g τ χ h₀ ζ d₀ ix single rr cc ff hf sh hs hv op y
    row col p a K₁ fld₁ char₁ σ U n hn Ω hτ hU x ω z ε hp h H original stop drop dist htwo
    forms scalar pool primes q hD prime stage hm sample coeff b model w hw c s₀ deleted hR hc T ht hd mask hbad lift hl hk idx hχ hq hdiv B hcB
  run_tac do dbg_trace "LP_TACTIC 118"
  have consume := singlePaidSameIndex35 (I:=I) (d₀:=d₀) (F:=F) (Vars:=Vars) (k:=2*r) (d:=d) (m:=m) (D:=D) (E:=E) (target:=target) (power:=power) (K:=K) (Cside:=Cside) (C:=C) (g:=g) (τ:=τ) (χ:=χ) (h₀:=h₀) (ζ:=ζ) (c:=c) (s₀:=s₀) (deleted:=deleted) ix single rr cc ff hf sh hs hv op y row col (fullPoint a (some x))
    n hn Ω U hτ ω coeff model w hw hR hc T ht hd mask hbad lift hl hk idx original pool q b hχ hq hdiv B hcB
  trace "Applied36.01 parameters"
  run_tac do dbg_trace "LP_TACTIC 121"
  have pa := @hsamp L m j D single row col p a
  trace "Applied36.02 field"
  run_tac do dbg_trace "LP_TACTIC 123"
  have pb := @pa K₁ fld₁ char₁ σ
  trace "Applied36.03 period"
  run_tac do dbg_trace "LP_TACTIC 125"
  have pc := @pb U n hn Ω hτ hU
  trace "Applied36.04 grid"
  run_tac do dbg_trace "LP_TACTIC 127"
  have pd := @pc x ω z ε hp
  trace "Applied36.05 stop"
  run_tac do dbg_trace "LP_TACTIC 129"
  have pe := @pd stop
  trace "Applied36.06 drop"
  run_tac do dbg_trace "LP_TACTIC 131"
  have pf := @pe drop
  trace "Applied36.07 distance"
  run_tac do dbg_trace "LP_TACTIC 133"
  have pg := @pf dist
  trace "Applied36.08 dimension"
  run_tac do dbg_trace "LP_TACTIC 135"
  have ph := @pg htwo
  trace "Applied36.09 pool"
  run_tac do dbg_trace "LP_TACTIC 137"
  have pi₁ := @ph pool primes q hD prime stage
  trace "Applied36.10 index"
  run_tac do dbg_trace "LP_TACTIC 139"
  have pj := @pi₁ hm
  trace "Applied36.11 condition"
  run_tac do dbg_trace "LP_TACTIC 141"
  have pk := @pj sample
  trace "Applied36.12 divisibility"
  run_tac do dbg_trace "LP_TACTIC 143"
  have pl := @pk nz hq hdiv
  trace "Applied36.13 complement"
  run_tac do dbg_trace "LP_TACTIC 145"
  have paid := @pl B hcB
  trace "Applied36.14 join"
  run_tac do dbg_trace "LP_TACTIC 147"
  have result := applyPaidEvidence36 consume paid
  run_tac do dbg_trace "LP_TACTIC 148"
  exact result
#print axioms singlePaidApplied36
end Q484.CompareFull.Split



