import Q484.SignedFull.SinglePaidStopped44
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
private theorem conditionedIndex45 {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {h : κ → ℂ} {forms : Set (κ → ℤ)}
    {pool : Finset ℕ} [∀ l : ↥pool, Fact l.val.Prime]
    {p k stage q m : ℕ} (hm : m = sampledIndex forms pool q)
    (sample : ConditionedAt e h forms pool p k stage q)
    [nz : NeZero (m^k)] (hq : q ∣ m^k) (hd : ∀ l : ↥pool, l.val ∣ m^k)
    (B : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hB : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val forms) (B l)) :
    (samplingSubgroup e pool hq hd B).index = m := by
  obtain ⟨_, _, bounds⟩ := sample.2.2.2.2.2.2
  revert nz hq hd
  rw [hm]
  intro _ _ _
  exact (bounds B hB).1
attribute [local irreducible] singlePaidMultipleAt32 singlePoincarePaidAtV7 ConditionedAt sampledIndex
theorem singlePaidSample45 {I : Type} [ordI : LinearOrder I] [fi : Fintype I] [fp : Fintype (PairIndex I)]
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
  have source := singlePaidStopped44 (L:=L) τ row col U hU Ω r₀ hr sign n v z hb
  refine source.elim fun j hj => ⟨j, hj.1, ?_⟩
  intro p hp h e F P
  refine (hj.2 p hp).elim fun seq hs => hs.elim fun aux ha => ?_
  refine ⟨seq, aux, ha.1, ?_⟩
  refine ha.2.elim fun nz hn => hn.elim fun hq hh => hh.elim fun hd ht => ?_
  refine ⟨nz, hq, hd, ht.mono fun t step => ?_⟩
  refine step.2.2.elim fun facts orbit => ?_
  letI : ∀ l : ↥(P t), Fact l.val.Prime := facts
  letI : NeZero (seq t ^ (2*r₀)) := nz t
  choose B hB using fun l : ↥(P t) =>
    (reducedEquationLattice l.val (singlePullForms28 (2*r₀) (F t))).exists_isCompl
  refine ⟨step.1, step.2.1, facts, B, hB, ?_, orbit⟩
  exact conditionedIndex45 step.1.2.2.1 step.1.2.2.2 (hq t) (hd t) B hB

#print axioms singlePaidSample45
end Q484.CompareFull.Split