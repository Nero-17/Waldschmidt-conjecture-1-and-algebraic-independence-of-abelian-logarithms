import Q484.SignedFull.SinglePaidPhysicalAt30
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
theorem singlePaidPhysicalApply30 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (r₀ m q : ℕ) [inst : NeZero (m^(2*r₀))] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^(2*r₀)) (hdiv : ∀ l : ↥pool, l.val ∣ m^(2*r₀))
    (forms : Set ((Fin (2*r₀) → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin (2*r₀) → SingleCol I (PairIndex I))
    (paid : singlePoincarePaidAtV7 row col U hU (2*r₀) m q pool hq hdiv forms scalar) :
    singlePaidPhysicalAt30 row col U hU r₀ m q pool hq hdiv forms scalar := by
  unfold singlePaidPhysicalAt30
  intro k Vars
  intro d₁ K₁ fld num ne E D target power K Cside C g τ χ ζ d₀ ix single rr cc ff hf sh hs hv op
  intro f a grid x n₁ hn Ω y param ω coeff w h₀ model c s₀ deleted hR hc T ht' hd mask hbad lift hl idx hD
  unfold singlePoincarePaidAtV7 at paid
  exact paid (E:=E) (target:=target) (power:=power) (K:=K) (Cside:=Cside) (C:=C) (d₀:=d₀) (d:=d₁) (F:=K₁) (Vars:=Vars) (D:=D) (g:=g) (χ:=χ) (τ:=τ) (h₀:=h₀)
    (ζ:=ζ) (c:=c) (s₀:=s₀) (deleted:=deleted) ix single rr cc ff hf sh hs hv op y param n₁ hn Ω ω
    coeff model w (fun _ => rfl) hR hc T ht' hd mask hbad lift hl idx hD

#print axioms singlePaidPhysicalApply30
end Q484.CompareFull.Split
