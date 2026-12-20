import Q484.SignedFull.SinglePaidMaskedApply30
import Q484.SignedFull.SinglePoincarePaidApplyV7
import Q484.SignedFull.SinglePoincareNormalizedV7
import Q484.SignedFull.SinglePaidPullSampling28
open Q484.Height
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open Q484.Scales Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
open Q484.Crystal Q484.Mixed Q484.Local
open scoped Classical
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 450000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
attribute [local irreducible] singlePoincarePaidAtV7 singlePaidMaskedAt30 ConditionedAt singlePullForms28 sampledIndex stageForms
private theorem maskedSeqJoin30 (k : ℕ) (P : ℕ → Finset ℕ)
    (Scale : (ℕ → ℕ) → Prop) (R : ℕ → ℕ → ℕ → Prop)
    (T : ∀ t m q : ℕ, q ∣ m^k → (∀ l : ↥(P t), l.val ∣ m^k) → Prop)
    (src : ∃ seq aux : ℕ → ℕ, Scale seq ∧ (∀ t, NeZero (seq t ^ k)) ∧
      (∀ t, aux t ∣ seq t ^ k) ∧ (∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ k) ∧
      ∀ᶠ t in atTop, R t (seq t) (aux t))
    (step : ∀ t m q hq hd, R t m q → T t m q hq hd) :
    ∃ seq aux : ℕ → ℕ, Scale seq ∧
      ∃ (_ : ∀ t, NeZero (seq t ^ k)) (hq : ∀ t, aux t ∣ seq t ^ k)
        (hd : ∀ t, ∀ l : ↥(P t), l.val ∣ seq t ^ k),
      ∀ᶠ t in atTop, R t (seq t) (aux t) ∧ T t (seq t) (aux t) (hq t) (hd t) := by
  obtain ⟨seq,aux,sc,nz,hq,hd,sel⟩ := src
  exact ⟨seq,aux,sc,nz,hq,hd,sel.mono fun t ht => ⟨ht,step t _ _ (hq t) (hd t) ht⟩⟩

theorem singlePaidMasked30 {I : Type} [ordI : LinearOrder I] [fi : Fintype I] [fp : Fintype (PairIndex I)]
    [fc : Fintype (Col I (PairIndex I))] [dc : DecidableEq (Col I (PairIndex I))]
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
    ∀ [inst : NeZero (seq t ^ (2*r₀))] [facts : ∀ l : ↥(P t), Fact l.val.Prime],
    @singlePaidMaskedAt30 I ordI fi fp fc dc row col U hU (2*r₀) (seq t) (aux t) inst (P t) facts
      (hq₀ t) (hd₀ t) (singlePullForms28 (2*r₀) (F t)) e := by
  intro d h e F P
  have hk : 0 < 2*r₀ := Nat.mul_pos (by decide) hr
  have source := @singlePoincareNormalizedV7 I (PairIndex I) fi fp inferInstance inferInstance fc dc
    r₀ row col sign n U v z 0 0 hU b hb j stop (2*r₀) (Nat.mul_le_mul_left 2 hr) p hp
  dsimp only at source
  have decEq : (fun a b : Fin (2*r₀) → SingleCol I (PairIndex I) =>
      Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin (2*r₀) → SingleCol I (PairIndex I))) :=
    Subsingleton.elim _ _
  rw [decEq] at source
  refine maskedSeqJoin30 (2*r₀) P (fun seq => PaperScale seq (fun t => degree b t (j t)))
    (fun t m q => (m = sampledIndex (F t) (P t) q ∧
        ConditionedAt (selectCol ∘ e) h (F t) (P t) p (2*r₀)
          (stageSize d (level b d t) (j t)) q ∧
        m = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) q ∧
        ConditionedAt e (fun a => h (selectCol ∘ a)) (singlePullForms28 (2*r₀) (F t))
          (P t) p (2*r₀) (stageSize d (level b d t) (j t)) q))
    (fun t m q hq hd => ∀ [inst : NeZero (m^(2*r₀))] [facts : ∀ l : ↥(P t), Fact l.val.Prime],
      @singlePaidMaskedAt30 I ordI fi fp fc dc row col U hU (2*r₀) m q inst (P t) facts
        hq hd (singlePullForms28 (2*r₀) (F t)) e) ?_ ?_
  · exact source
  intro t m q hq hd ht inst facts
  have paid : @singlePoincarePaidAtV7 I ordI fi fp fc dc row col U hU (2*r₀) m q inst (P t) facts
      hq hd (singlePullForms28 (2*r₀) (F t)) e :=
    @singlePoincarePaidApplyV7 I ordI fi fp fc dc row col U hU (2*r₀) m q
      inst (P t) facts hq hd hk sign n v z (cutoff b t)
      (stageError d (level b d t)) (j t) (stageSize d (level b d t) (j t)) p ht.2.2.1 ht.2.2.2
  exact @singlePaidMaskedApply30 I ordI fi fp fc dc row col U hU (2*r₀) m q inst (P t) facts
    hq hd (singlePullForms28 (2*r₀) (F t)) e paid

#print axioms singlePaidMasked30
end Q484.CompareFull.Split

