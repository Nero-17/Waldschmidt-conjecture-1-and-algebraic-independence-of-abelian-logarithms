import Q484.CrystalFull.TransportSourceBridge
import Q484.CrystalFull.TransportReferenceSource
namespace Q484.Crystal
universe u
variable {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K] {p : ℕ}
  [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
local notation "O" => traceTransportBall K

def TransportSourceAt (p e : ℕ) [Fact p.Prime] [Algebra ℤ_[p] O]
    (E W : WeierstrassCurve.Affine O) [E.IsElliptic] [W.IsElliptic]
    (Q : Matrix (Fin 2) (Fin 2) K)
    (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (O ⧸ (Ideal.span {(p:O)})^(n+1))) : Prop :=
  ∃ X : Matrix (Fin 2) (Fin 2) O,
    Q = traceGauge (transportShortEntry E) * X.map (traceTransportBall K).subtype * traceGauge (-transportShortEntry E) ∧
    ∀ n : ℕ, let π := Ideal.Quotient.mk ((Ideal.span {(p:O)})^(n+1))
    TransportDoubleSource (traceTransportPadicPD p _) (n+1) (E.map π) (W.map π) p e (X.map π) (Z n)

theorem transport_source_read {e : ℕ}
    {E W : WeierstrassCurve.Affine O} [E.IsElliptic] [W.IsElliptic]
    {Q : Matrix (Fin 2) (Fin 2) K}
    {Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2) (O ⧸ (Ideal.span {(p:O)})^(n+1))}
    (data : TransportSourceAt p e E W Q Z) :
  ∃ X : Matrix (Fin 2) (Fin 2) O,
    Q = traceGauge (transportShortEntry E) * X.map (traceTransportBall K).subtype * traceGauge (-transportShortEntry E) ∧
    ∀ n : ℕ, let π := Ideal.Quotient.mk ((Ideal.span {(p:O)})^(n+1))
    ∀ P : TraceFrobAction (traceTransportPadicPD p _) (p^(n+1)) (E.map π) (W.map π) (p^e),
    TransportLiftDiagram P (X.map π) (Z n) := by
  obtain ⟨X,hX,d⟩ := data
  refine ⟨X,hX,?_⟩
  intro n π P
  have hn : (p:O ⧸ (Ideal.span {(p:O)})^(n+1))^(n+1) = 0 := by
    rw [← map_natCast π,← map_pow,Ideal.Quotient.eq_zero_iff_mem,Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  exact TransportLiftDiagram.ofDoubleSource (Ideal.subset_span (Set.mem_singleton _))
    _ rfl (Fact.out : p.Prime) hn P (d n)
#print axioms transport_source_read
end Q484.Crystal
