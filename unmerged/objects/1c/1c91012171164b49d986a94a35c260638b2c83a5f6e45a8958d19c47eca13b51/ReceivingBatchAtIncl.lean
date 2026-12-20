import Q484.HeightFull.ReceivingBatchAtTrace
namespace Q484.HeightGrid
open Q484.Division IsDedekindDomain Q484.Height NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
variable (p : ℕ) [Fact p.Prime] {F : Type} [Field F] [NumberField F]
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (U : Matrix (Fin 2) (Fin 2) ℂ)
    (W : Submodule ℂ (MarkPower I J r)) (Φ : MarkPower I J r →L[ℂ] ℂ)
    (radius : ℝ) (t d : ℕ)

set_option maxHeartbeats 4500000 in
theorem ReceivingBatchAt.receiving_batch_trace_incl {E : Type} [Field E] [CharZero E] (x₀ : MarkParam I J → E)
    (incl : ∀ v, E →+* receiveField F p place v)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (batch : ReceivingBatchAt row col r f a p (F:=F) place (fun v => incl v ∘ x₀) U W Φ radius t d)
    (hz : aeval (projectMarks x₀) f = 0) :
    Nonempty (TraceData (aeval (projectMarks x₀) f) W Φ (fun _ : Option (MarkParam I J → Fin (t*d+1)) => 1)
      (fun i => aeval (projectMarks (fullPoint a i)) f) (gridTensor row col r U f a) none radius) := by
  exact ReceivingBatchAt.receiving_batch_trace row col r f a p (F:=F) place
    (fun v => incl v ∘ x₀) U W Φ radius t d x₀
    (fun v => ⟨(incl v).toRatAlgHom, rfl⟩) ha batch hz
#print axioms ReceivingBatchAt.receiving_batch_trace_incl
end
end Q484.HeightGrid
