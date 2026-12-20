import Q484.SignedFull.SinglePaidMaskedAt30
import Q484.SignedFull.SingleMaskedDelete26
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
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

open Filter Q484.Signed Q484.QuantTheta Q484.Main Q484.NodeVary Q484.Stopping Matrix
theorem singlePaidMaskedApply30 {I : Type} [LinearOrder I] [Fintype I] [Fintype (PairIndex I)]
    [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (row col : PairIndex I → I) (U : Matrix (Fin 2) (Fin 2) ℂ) (hU : U.det ≠ 0)
    (k m q : ℕ) [inst : NeZero (m^k)] (pool : Finset ℕ) [facts : ∀ l : ↥pool, Fact l.val.Prime]
    (hq : q ∣ m^k) (hdiv : ∀ l : ↥pool, l.val ∣ m^k)
    (forms : Set ((Fin k → SingleCol I (PairIndex I)) → ℤ))
    (scalar : Fin k → SingleCol I (PairIndex I))
    (paid : singlePoincarePaidAtV7 row col U hU k m q pool hq hdiv forms scalar) :
    singlePaidMaskedAt30 row col U hU k m q pool hq hdiv forms scalar := by
  unfold singlePoincarePaidAtV7 at paid
  unfold singlePaidMaskedAt30
  intro d₁ K₁ fld num Vars ne E D target power K Cside C g τ χ h₀ ζ d₀ ix single rr cc ff hf sh hs hv op y param n₁ hn Ω ω coeff model w hw c hr8 hc T ht' except₀ count deleted lift hl hD
  have hR : 0 < smoothR m := by linarith only [hr8]
  have hc₁ : 2+2*(c:ℝ)+4*((0:ℕ):ℝ) ≤ smoothR m := by simpa using hc
  let idx : Fin (k*(⌈(X m)^3⌉₊*d₁)) ≃ Fin k × (Fin ⌈(X m)^3⌉₊) × Fin d₁ :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_fin, Fintype.card_prod])
  obtain ⟨hd,hbad⟩ := singleMaskedDelete26 (JetIndex d₁ (jetOrder m)) hr8
    (fun _ : Unit => except₀) (fun _ => count)
  exact paid (d:=d₁) (F:=K₁) (Vars:=Vars) (D:=D)
    (E:=E) (target:=target) (power:=power) (K:=K) (Cside:=Cside) (C:=C) (d₀:=d₀)
    (g:=g) (χ:=χ) (τ:=τ) (h₀:=h₀) (ζ:=ζ) (c:=c) (s₀:=0) (deleted:=deleted)
    ix single rr cc ff hf sh hs hv op y param n₁ hn Ω ω coeff model w hw hR hc₁ T ht'
    hd (fun _ _ => Finset.univ ×ˢ except₀) (fun _ _ => hbad ()) lift hl idx hD

#print axioms singlePaidMaskedApply30
end Q484.CompareFull.Split

