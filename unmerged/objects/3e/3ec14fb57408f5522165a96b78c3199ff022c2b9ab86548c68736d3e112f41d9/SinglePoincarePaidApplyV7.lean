import Q484.SignedFull.SinglePoincarePaidAtV7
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
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
theorem singlePoincarePaidApplyV7 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (k m q : ℕ) [inst : NeZero (m^k)] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
    (hk : 0 < k) (sign n : ℂ) (v : I → ℂ × ℂ) (z : PairIndex I → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j l p : ℕ) :
    let w := markNormalized row col sign n U v z 0 0
    let forms := singlePullForms28 k (stageForms (symmetryForms (Col I (PairIndex I)) k)
      (pureCoordinates k w) H ε j)
    let scalar := fun _ : Fin k => (Sum.inl () : SingleCol I (PairIndex I))
    m = sampledIndex forms pool q →
    ConditionedAt scalar (selectTensor ℂ k (pureCoordinates k w)) forms pool p k l q →
    singlePoincarePaidAtV7 row col U hU k m q pool hq hdiv forms scalar := by
  intro w₁ forms scalar hm sample
  change singlePoincarePaidAtV7 row col U hU k m q pool hq hdiv forms scalar
  unfold singlePoincarePaidAtV7
  intro d₁ K₁ fld num Vars ne E D target power K Cside C g τ χ h₀ ζ d₀ ix single rr cc ff hf sh hs hv op y param n₁ hn Ω ω coeff model w hw c s₀ deleted hR hc T ht' hd mask hbad lift hl idx hD
  exact singlePaidPullSampling28 (k:=k) (d:=d₁) (m:=m) (F:=K₁) (Vars:=Vars) (D:=D)
    (E:=E) (target:=target) (power:=power) (K:=K) (Cside:=Cside) (C:=C) (d₀:=d₀)
    (I:=I) (g:=g) (χ:=χ) (τ:=τ) (h₀:=h₀) (ζ:=ζ) (c:=c) (s₀:=s₀) (deleted:=deleted)
    ix single rr cc ff hf sh hs hv op y row col param n₁ hn Ω U hU ω coeff model w hw hR hc T ht'
    hd mask hbad lift hl hk idx sign n v z H ε j l pool hD p q hm sample hq hdiv

#print axioms singlePoincarePaidApplyV7

end Q484.CompareFull.Split
