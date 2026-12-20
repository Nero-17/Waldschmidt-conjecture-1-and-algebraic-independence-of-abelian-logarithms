import Q484.Crystal.TraceTransportCompleteTrace
import Q484.Crystal.TraceTransportGauge

namespace Q484.Crystal
open WeierstrassCurve
universe u
variable {S R : Type u} [CommRing S] [Algebra ℚ S] [CommRing R]
set_option maxHeartbeats 3200000

theorem transport_short_small {ε : S} {E W : WeierstrassCurve.Affine S}
    [E.IsElliptic] [W.IsElliptic] (P : TraceSmallAction ε E W)
    (he : ε^2 = 0)
    (hEW : E.map (Ideal.Quotient.mk (Ideal.span {ε})) = W.map (Ideal.Quotient.mk (Ideal.span {ε}))) :
    ∃ c c' A B A' B' α β h : S,
      12*c = E.b₂ ∧ 12*c' = W.b₂ ∧ A = 12*c^2-2*E.b₄ ∧ B = 4*c^3-A*c-E.b₆ ∧
      A' = 12*c'^2-2*W.b₄ ∧ B' = 4*c'^3-A'*c'-W.b₆ ∧
      α ∈ Ideal.span {ε} ∧ β ∈ Ideal.span {ε} ∧ 12*h = A*β ∧
      A'-A = -4*α*A-6*β*B ∧ B'-B = -6*α*B-4*A*h ∧
      traceGauge (-c') * P.matrix * traceGauge c = !![1+α, β; -h, 1-α] := by
  obtain ⟨c,c',A,B,A',B',α,β,h,hc,hc',ha,hb,ha',hb',hα,hβ,hh,da,db,mat⟩ :=
    trace_transport_short_matrix P he hEW
  refine ⟨c,c',A,B,A',B',α,β,h,hc,hc',ha,hb,ha',hb',hα,hβ,hh,da,db,?_⟩
  let I := Ideal.span {ε}
  let π := Ideal.Quotient.mk I
  have d : c'-c ∈ I := by
    apply Ideal.Quotient.eq.mp
    have h₂ : π W.b₂ = π E.b₂ := by
      simpa only [Affine.map,map_b₂] using congrArg WeierstrassCurve.b₂ hEW.symm
    rw [← hc',← hc,map_mul,map_mul] at h₂
    have hu : IsUnit (12:S) := by
      simpa only [map_ofNat] using (show IsUnit (12:ℚ) from
        isUnit_iff_ne_zero.mpr (by norm_num)).map (algebraMap ℚ S)
    exact (hu.map π).mul_left_cancel h₂
  have zero (x : S) (hx : x ∈ I) : (c'-c)*x = 0 := by
    obtain ⟨a,ea⟩ := Ideal.mem_span_singleton.mp d
    obtain ⟨b,eb⟩ := Ideal.mem_span_singleton.mp hx
    rw [ea,eb,mul_mul_mul_comm,← sq,he,zero_mul]
  rw [mat]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [traceGauge,Matrix.mul_apply,Fin.sum_univ_two] <;> try ring
  · linear_combination -zero α hα
  · linear_combination -zero β hβ

variable {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [IsAdicComplete (Ideal.span {(p:R)}) R]

theorem transport_short_connection (E : WeierstrassCurve.Affine R) [E.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (d : Derivation ℤ_[p] R R) (f : R →+* S) :
    let W := (E.map (algebraMap R (DualNumber R))).map (traceDualMap f)
    let W' := (E.map (splitGraph d)).map (traceDualMap f)
    let M := traceTransportDual 1 (traceCompleteConnection E hu d)
    let I := Ideal.span {traceDualMap f DualNumber.eps}
    ∃ c c' A B A' B' α β h : DualNumber S,
      12*c = W.b₂ ∧ 12*c' = W'.b₂ ∧ A = 12*c^2-2*W.b₄ ∧ B = 4*c^3-A*c-W.b₆ ∧
      A' = 12*c'^2-2*W'.b₄ ∧ B' = 4*c'^3-A'*c'-W'.b₆ ∧
      α ∈ I ∧ β ∈ I ∧ 12*h = A*β ∧
      A'-A = -4*α*A-6*β*B ∧ B'-B = -6*α*B-4*A*h ∧
      traceGauge (-c') * M.map (traceDualMap f) * traceGauge c = !![1+α, β; -h, 1-α] := by
  intro W W' M I
  obtain ⟨P⟩ := trace_transport_small_variation E (splitGraph d) (fun _ => rfl)
  have he : (DualNumber.eps : DualNumber R)^2 = 0 := by rw [sq,DualNumber.eps_mul_eps]
  obtain ⟨Q,hQ⟩ := TraceSmallAction.extend (traceDualMap f) he P
  unfold M
  rw [← trace_transport_small_complete E hu d P,hQ]
  refine transport_short_small Q (by rw [← map_pow,he,map_zero]) ?_
  apply trace_transport_short_reduction (splitGraph d) (fun _ => rfl) E (traceDualMap f)
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

end Q484.Crystal
