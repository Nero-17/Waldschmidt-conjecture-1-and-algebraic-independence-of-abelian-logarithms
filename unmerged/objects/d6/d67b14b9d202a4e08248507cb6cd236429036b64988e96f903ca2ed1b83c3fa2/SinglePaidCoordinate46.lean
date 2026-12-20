import Q484.SignedFull.SinglePaidSample45
import Q484.SignedFull.SinglePaidApplied36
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
theorem singlePaidDiagonal46 {I J : Type} (row col : J → I)
    (sign n : ℂ) (U : Matrix (Fin 2) (Fin 2) ℂ) (v : I → ℂ × ℂ) (z : J → ℂ) (k : ℕ) :
    diagonalTensor ℂ k (pureCoordinates k (markNormalized row col sign n U v z 0 0 ∘ selectCol)) =
      pureCoordinates k (markNormalized row col sign n U v z 0 0) := by
  rw [diagonalTensor_pure]
  apply congrArg (pureCoordinates k)
  funext i
  cases i <;> rfl
attribute [local irreducible] singlePaidMultipleAt32 singlePoincarePaidAtV7 ConditionedAt sampledIndex
theorem singlePaidCoordinate46 {I : Type} [ordI : LinearOrder I] [fi : Fintype I] [fp : Fintype (PairIndex I)]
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
    ∃ j : ℕ → ℕ, (∀ᶠ t in atTop, markStopped r₀ d
      (markNormalized row col sign n (U s) v z 0 0) (cutoff b t) (level b d t) (j t)) ∧
    ∀ p : ℕ, p.Prime →
    let h := diagonalTensor ℂ (2*r₀)
      (pureCoordinates (2*r₀) (markNormalized row col sign n (U s) v z 0 0 ∘ selectCol))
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
        ConditionedAt e (pureCoordinates (2*r₀) (markNormalized row col sign n (U s) v z 0 0 ∘ selectCol)) (singlePullForms28 (2*r₀) (F t))
          (P t) p (2*r₀) (stageSize d (level b d t) (j t)) (aux t)) ∧
    sampledIndex (F t) (P t) (aux t) = sampledIndex (singlePullForms28 (2*r₀) (F t)) (P t) (aux t) ∧
    ∃ facts : ∀ l : ↥(P t), Fact l.val.Prime,
      letI := facts
      letI := nz t
      ∃ B : ∀ l : ↥(P t), Submodule (ZMod l.val) ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ZMod l.val),
        (∀ l : ↥(P t), IsCompl (reducedEquationLattice l.val (singlePullForms28 (2*r₀) (F t))) (B l)) ∧
        (samplingSubgroup e (P t) (hq₀ t) (hd₀ t) B).index = seq t ∧
        ∀ γ : M ≃ₐ[L] M,
          let s' := ((orbitEmbedding τ γ).toRingHom.comp (algebraMap L₀ M)).toRatAlgHom
          U s' = U s ∧ Ω s' = Ω s ∧
          @singlePaidMultipleAt32 I ordI fi fp fc dc row col (U s') (hU s') r₀ (seq t) (aux t)
            (nz t) (P t) facts (hq₀ t) (hd₀ t) (singlePullForms28 (2*r₀) (F t)) e := by
  intro s d
  have source := singlePaidSample45 (L:=L) τ row col U hU Ω r₀ hr sign n v z hb
  refine source.elim fun j hj => ⟨j, hj.1, ?_⟩
  intro p hp
  rw [singlePaidDiagonal46 row col sign n (U s) v z (2*r₀)]
  exact hj.2 p hp

#print axioms singlePaidDiagonal46
#print axioms singlePaidCoordinate46
end Q484.CompareFull.Split