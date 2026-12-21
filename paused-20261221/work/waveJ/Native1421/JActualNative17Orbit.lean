import Q484.HeightFull.ChosenOrbitSequenceAt
import Q484.HeightFull.N7ExactSampling
import Q484.HeightFull.N7JointAvoidance
import Q484.HeightFull.RankStopWaveChoice
import Q484.HeightFull.RankStopStageWave
import Q484.HeightFull.RankStopWaveSequence
namespace Q484.CompareFull.Split
open Q484.Main Q484.Stopping Q484.NodeVary Q484.QuantTheta
open Q484.Signed Q484.Local
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open scoped Classical
set_option maxHeartbeats 14000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Q484.Arch Q484.Mixed Q484.ChartPhysical Q484.FourierCut Q484.Height Q484.Crystal MvPolynomial Matrix
variable {d : ℕ}
open Filter

open Q484.Height.MarkedProjection
local notation "ω" => (2 * Real.pi * Complex.I : ℂ)
open Q484.HeightGrid.Direct Q484.Signed.Direct Q484.ReceivingFull Q484.Signed Q484.Division IsDedekindDomain NumberField Q484.Upper Q484.HeightFull
set_option backward.isDefEq.respectTransparency true
theorem native17OrbitFromPadic {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (r : ℕ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
    (hd : d = Fintype.card (MarkWord I J (2*r)))
    (w : Col I J → ℂ) (hw : w .scalar ≠ 0) {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, markStopped r d w (cutoff b t) (level b d t) (j t))
    (p : ℕ) (hp : p.Prime) (power : ℕ)
    (hr : 0 < r) (hdim : 0 < d) (hexponent : 0 < exponent d (2*r)) (C u₀ : ℕ) :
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
    let cA := ((C+131:ℕ):ℝ)
    let budget := cA+2
    let Emin := cA+4
    ∃ (C₁ z E : ℝ) (v₀ : ℕ) (Cside : ℝ), Emin ≤ E ∧ 154 ≤ v₀ ∧
      ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ Cside ∧ ((u₀+50:ℕ):ℝ) ≤ C₁ ∧
      max (E+3) (budget+4+6) + 4 ≤ ((u₀+v₀:ℕ):ℝ) ∧ C₁ ≤ z ∧ 6*z+1 ≤ E ∧
    (∀ᶠ t in atTop, (seq t : ℝ) * (Q484.Scales.degree b t (j t) : ℝ) ^ (2 * exponent d (2*r)) *
      smoothR (seq t) ^ ((u₀+v₀+v₀+50:ℕ):ℝ) ≤ (seq t : ℝ) ^ 2) ∧
    rankStopWaveRun row col r f a b j seq d power budget C₁ E Cside ∧
    ∀ (eF : ℕ) (BF cM α₁ : ℝ) (_ : 0 < α₁)
    {Base : Type} [Field Base] [NumberField Base]
    [Fact p.Prime] (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    [(Ideal.span {(p : ℤ)}).IsMaximal]
    {L : Type} [Field L] [NumberField L] [Algebra L ℂ]
    (x : MarkParam I J → ℚ_[p])
    (data : ∀ᶠ i in atTop, seq i = sampledIndex (F i) (P i) (aux i) → ConditionedAt e h (F i) (P i) p (2*r) (stageSize d (level b d i) (j i)) (aux i) → ChosenOrbitData row col r f a (2*r) d eF 3 BF ((C+131:ℕ):ℝ) cM cA E budget α₁
      p place L x (seq i) (Q484.Scales.degree b i (j i)) (2*(gridZ (seq i))⁻¹)),
    ChosenOrbitSequenceAt row col r f a p x seq := by
  intro h e F P
  obtain ⟨bit,small,many,nonempty,seq,aux,scale,nz,hq,hdvd,selected,
    C₁,z,E,v₀,Cside,hE,hv,hs,hc,ht,hz,he,hp₀,run,finish⟩ :=
    n7ExactSampling row col r f a hd w hw hb stop p hp power hr hdim hexponent C u₀
  refine ⟨bit,small,many,nonempty,seq,aux,scale,nz,hq,hdvd,selected,
    C₁,z,E,v₀,Cside,hE,hv,hs,hc,ht,hz,he,hp₀,run,?_⟩
  intro eF BF cM α₁ hα Base _ _ _ place _ _ _ L _ _ _ x data
  refine finish eF BF cM α₁ hα place (L:=L) x ?_
  filter_upwards [data,selected] with i hi hchosen
  exact (hi hchosen.1 hchosen.2).toAt row col r f a

#print axioms native17OrbitFromPadic
end Q484.CompareFull.Split
