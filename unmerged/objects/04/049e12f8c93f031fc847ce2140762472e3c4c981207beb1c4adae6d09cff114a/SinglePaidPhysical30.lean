import Q484.SignedFull.SinglePaidPhysicalApply30
import Q484.SignedFull.SinglePoincarePaidV7
import Q484.SignedFull.SinglePhysicalSource28
import Q484.SignedFull.SinglePoincarePaidApplyV7
import Q484.SignedFull.SinglePoincareNormalizedV7
import Q484.SignedFull.SinglePaidPullSampling28
open Q484.Height Q484.Signed.Direct Q484.Height.MarkedProjection Q484.HeightDisk Q484.Arch Q484.ChartPhysical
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

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
theorem singlePaidPhysical30 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (r₀ : ℕ) (hr : 0 < r₀) (row col : (PairIndex I) → I) (sign n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (v : I → ℂ × ℂ) (z : (PairIndex I) → ℂ) (hU : U.det ≠ 0)
    {b : ℕ} (hb : 0 < b) {j : ℕ → ℕ}
    (stop : ∀ᶠ t in atTop, let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
      markStopped r₀ d (markNormalized row col sign n U v z 0 0) (cutoff b t) (level b d t) (j t))
    (p : ℕ) (hp : p.Prime) :
    let d := Fintype.card (MarkWord I (PairIndex I) (2*r₀))
    let h := pureCoordinates (2*r₀) (markNormalized row col sign n U v z 0 0)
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
    let k := 2*r₀
    let m := seq t
    ∀ [inst : NeZero (m^k)],
    let pool := P t
    ∀ [facts : ∀ l : ↥pool, Fact l.val.Prime],
    let hq := hq₀ t
    let hdiv := hd₀ t
    let forms := singlePullForms28 k (F t)
    let scalar := e
    @singlePaidPhysicalAt30 I _ _ _ _ _ row col U hU r₀ m (aux t) inst pool facts hq hdiv forms scalar := by
  intro d h e F P
  have source := singlePoincarePaidV7 r₀ hr row col sign n U v z hU hb stop p hp
  refine Exists.imp (fun seq hseq => ?_) source
  refine Exists.imp (fun aux haux => ?_) hseq
  refine And.imp_right (fun rest => ?_) haux
  refine Exists.imp (fun nz hnz => ?_) rest
  refine Exists.imp (fun hq₀ hhq => ?_) hnz
  refine Exists.imp (fun hd₀ sel => ?_) hhq
  refine sel.mono ?_
  intro t ht
  refine ⟨ht.1,?_⟩
  intro k m inst pool facts hq hdiv forms scalar
  exact @singlePaidPhysicalApply30 I _ _ _ _ _ row col U hU r₀ m (aux t) inst pool facts
    hq hdiv forms scalar (@And.right _ _ ht inst facts)

#print axioms singlePaidPhysical30
end Q484.CompareFull.Split
