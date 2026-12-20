import Q484.SignedFull.SinglePaidMultipleReal43
import Q484.SignedFull.ScaledChoice
open Q484.Height Q484.Signed.Direct Q484.Height.MarkedProjection Q484.HeightDisk Q484.Arch Q484.ChartPhysical
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1600000
set_option pp.proofs false
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
attribute [local irreducible] singlePaidMultipleAt32 singlePoincarePaidAtV7 ConditionedAt sampledIndex
theorem singlePaidStoppedStrong46 {I : Type} [ordI : LinearOrder I] [fi : Fintype I] [fp : Fintype (PairIndex I)]
    [fc : Fintype (Col I (PairIndex I))] [dc : DecidableEq (Col I (PairIndex I))]
    {L₀ L M : Type} [Field L₀] [Field L] [Field M]
    [NumberField L₀] [NumberField L] [NumberField M]
    [Algebra L₀ L] [Algebra L M] [Algebra L₀ M]
    [IsScalarTower L₀ L M] [IsScalarTower ℚ L M]
    (τ : M →ₐ[ℚ] ℂ) (row col : PairIndex I → I)
    (U : (L₀ →ₐ[ℚ] ℂ) → Matrix (Fin 2) (Fin 2) ℂ) (hU : ∀ s, (U s).det ≠ 0)
    (Ω : (L₀ →ₐ[ℚ] ℂ) → ((ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)))
    (r₀ : ℕ) (hr : 0 < r₀) (sign n : ℂ) (v : I → ℂ × ℂ) (z : PairIndex I → ℂ)
    {b : ℕ} (hb : 0 < b) :
    let s := (τ.toRingHom.comp (algebraMap L₀ M)).toRatAlgHom
    let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    ∃ j : ℕ → ℕ,
    Tendsto (fun t => stageSize d (level b d t) (j t)) atTop atTop ∧
    (∀ᶠ t : ℕ in atTop, ∀ i < j t,
        cutoff b t i ≤ ((2^((stageSize d (level b d t) (j t))^4) : ℕ) : ℤ) ∧
        stageError d (level b d t) i ≤ ((2:ℝ)^(2*(stageSize d (level b d t) (j t))^5))⁻¹) ∧
    (∀ᶠ t in atTop, markStopped r₀ d
      (markNormalized row col sign n (U s) v z 0 0) (cutoff b t) (level b d t) (j t)) ∧
    ∀ p : ℕ, p.Prime →
    let h := pureCoordinates (2*r₀) (markNormalized row col sign n (U s) v z 0 0)
    let e := fun _ : Fin (2*r₀) => (Sum.inl () : SingleCol I (PairIndex I))
    let F := fun t => stageForms (symmetryForms (Col I (PairIndex I)) (2*r₀)) h (cutoff b t)
      (stageError d (level b d t)) (j t)
    let P := scaledPool b j
    ∃ seq aux : ℕ → ℕ, PaperScale seq (fun t => degree b t (j t)) ∧
      ∃ (nz : ∀ t, NeZero (seq t ^ (2*r₀))) (hq₀ : ∀ t, aux t ∣ seq t ^ (2*r₀))
      (hd₀ : ∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ (2*r₀)),
      ∀ᶠ t in atTop, (seq t = sampledIndex (F t) (P t) (aux t) ∧
        ConditionedAt (selectCol ∘ e) h (F t) (P t) p (2*r₀)
          (stageSize d (level b d t) (j t)) (aux t) ∧
        seq t = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
        ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
          (P t) p (2*r₀) (stageSize d (level b d t) (j t)) (aux t)) ∧
    sampledIndex (F t) (P t) (aux t) = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
    ∃ facts : ∀ l : ↥(P t), Fact l.val.Prime, ∀ γ : M ≃ₐ[L] M,
      let s' := ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ M)).toRatAlgHom
      U s' = U s ∧ Ω s' = Ω s ∧
      @singlePaidMultipleAt32 I ordI fi fp fc dc row col (U s') (hU s') r₀ (seq t) (aux t)
        (nz t) (P t) facts (hq₀ t) (hd₀ t) (singlePullForms28 (2*r₀) (F t)) e := by
  intro s d
  let w := markNormalized row col sign n (U s) v z 0 0
  obtain ⟨j, growth, stop, prev⟩ := choose_scaled_marked_sequence r₀ d rfl w (hU s) hb
  refine ⟨j, growth, prev, stop, ?_⟩
  intro p hp
  exact singlePaidMultipleReal43 (L:=L) τ row col U hU Ω r₀ hr sign n v z hb (j:=j) stop p hp

#print axioms singlePaidStoppedStrong46
end Q484.CompareFull.Split

