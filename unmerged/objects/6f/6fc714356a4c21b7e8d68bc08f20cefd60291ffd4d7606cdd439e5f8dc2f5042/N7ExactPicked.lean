import Q484.HeightFull.RankStopActualPositive
import Q484.HeightFull.N7JointAvoidance
import Q484.HeightFull.RankStopActualPicked
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 18000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
variable {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
local notation "J" => (PairIndex I)
open Q484.Signed.Direct Q484.HeightDisk
open NumberField IsDedekindDomain Q484.HeightGrid Q484.Division Q484.MovingCompare
open scoped NumberField
open Q484.HeightGrid.Direct Q484.ReceivingFull Q484.PositiveSection

theorem n7ExactPicked [Nonempty I]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t))
    (power : ℕ)
    (hr : 0 < r)  (c C eF : ℕ) (BF A₀ cM α₁ : ℝ) (ha : 0 < α₁) 
    (hA : 0 ≤ A₀)  (p : ℕ) [Fact p.Prime]
      
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hΩ : U.det ≠ 0)
    (hU : ∀ v : ℂ × ℂ, U *ᵥ periodPair v = periodPair (U.det • Ω.symm v))
    (p₁ u₀ : ℕ) (hu₀ : 41 ≤ u₀) (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀)
    (Wbase : WeierstrassCurve ℚ) (W T₁ : PowerSeries ℚ) (hw₀ : LongWEquation Wbase W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T₁) = PowerSeries.subst (PowerSeries.X*T₁) (longField Wbase W))
    {K₀ : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K₀ i)] [∀ i, IsEmpty (K₀ i)]
    (n : ℕ) (hpos : 0 < n) (hdet : U.det = 2 * Real.pi * Complex.I)
    (periods : FW.Periods) (ha₀ : (Ω (1,0)).1 = periods.a) (hb₀ : (Ω (0,1)).1 = periods.b)
    (curve : EllipticChart K₀) (simple : ∀ z, curve.S z = 0 → deriv curve.S z ≠ 0)
    (zeros : ∀ z, curve.S z = 0 → ∃ k, z = FW.period periods k)
    (hp : 1 ≤ p₁) (s₀ : ℕ)
    {Base : Type} [Field Base] [NumberField Base]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal] (L : Type) [Field L] [NumberField L] [Algebra L ℂ]
    {E₀ : Type} [Field E₀] [CharZero E₀] (x : MarkParam I J → E₀)
    :
    let h := pureCoordinates (2*r) w
    let e := fun _ : Fin (2*r) => (Col.scalar : Col I J)
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ bit : ℕ → ℕ,
      (∀ᶠ t in atTop, ∀ i < j t, cutoff b t i ≤ (2:ℤ)^(bit t)) ∧
      (∀ q : ℕ, ∀ᶠ t in atTop, 2*(q + bit t*(d+1)) ≤ (P t).card) ∧
      (∀ᶠ t in atTop, (P t).Nonempty) ∧
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => Q484.Scales.degree b t (j t)) ∧
      (∀ t, NeZero (seq t ^ (2*r))) ∧ (∀ t, aux t ∣ seq t ^ (2*r)) ∧
      (∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ (2*r)) ∧
      (∀ᶠ t in atTop, seq t = sampledIndex (F t) (P t) (aux t) ∧
      ConditionedAt e h (F t) (P t) p (2*r) (stageSize d (level b d t) (j t)) (aux t)) ∧
    ∀ (scale : PaperScale seq (fun i => Q484.Scales.degree b i (j i))),
    ∀ (cA : ℝ) (hca : ((C+131:ℕ):ℝ) ≤ cA),
    let d := Fintype.card (Col I J)
    let ix := (Fintype.equivFin (Col I J)).symm
    let hd : 0 < d := Fintype.card_pos_iff.mpr ⟨Col.scalar⟩
    let hex : 0 < exponent d (2*r) := by unfold exponent; positivity
    let hc₀ : 0 < gridDenominator row col r f a := (fixed_grid_denominator row col r f a).choose_spec.1
    let ha' : 43 ≤ ((C+130:ℕ):ℝ) := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) C)]
    let hA' : ((C+130:ℕ):ℝ)+1 ≤ cA := by push_cast at hca ⊢; linarith

    let budget := cA+2
    let Emin := cA+4
    (∀ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E → ∀ hv : 154 ≤ v₀,
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside → ((u₀+50:ℕ):ℝ) ≤ C₁ →
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) → C₁ ≤ z → 6*z+1 ≤ E →
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) →
    rankStopActualSupply row col r f a b j seq d power budget C₁ E Cside scale hr hd c C eF BF A₀ cA cM α₁ ha hex hA ix p hc₀ (A:=((C+130:ℕ):ℝ)) ha' hA' Ω U hΩ hU p₁ u₀ v₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp hv s₀ place L x) →
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro h e F P
  obtain ⟨bit,small,many,nonempty,seq,aux,scale,nz,hq,hdvd,selected⟩ :=
    n7JointAvoidance r d hd w hw hb stop p (2*r) (Fact.out : p.Prime) (by omega)
  refine ⟨bit,small,many,nonempty,seq,aux,scale,nz,hq,hdvd,?_,?_⟩
  · exact selected.mono fun _ hs => ⟨hs.1,hs.2.1⟩
  · intro scaleAt
    exact rankStopActualPositive row col r f a b j seq power hb scaleAt hr c C eF
      BF A₀ cM α₁ ha hA p Ω U hΩ hU p₁ u₀ hu₀ a₀ ha₁ Wbase W T₁ hw₀ hflow
      (K₀:=K₀) n hpos hdet periods ha₀ hb₀ curve simple zeros hp s₀ place L x

#print axioms n7ExactPicked
end Q484.CompareFull.Split
