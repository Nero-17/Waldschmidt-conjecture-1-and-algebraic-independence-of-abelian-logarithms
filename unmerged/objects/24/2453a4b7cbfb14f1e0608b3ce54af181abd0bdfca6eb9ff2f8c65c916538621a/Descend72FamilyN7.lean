import Q484.CrystalFull.TransportIntegralFamily
import Q484.CrystalFull.Descend72ScalarN7
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72FamilyN7
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (single : ∀ (k : IntermediateField (ZMod p) (ResidueField O)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField O)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField O)) = Y → (∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point)) →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField O)) ∘ T) a →
        AtSomePlace (K := F) p V T)
    {I : Type*} [Finite I] (L₀ : IntermediateField ℚ F) [FiniteDimensional ℚ L₀]
    (Y : I → WeierstrassCurve (ResidueField O)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)) :
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧ L₀ ≤ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : I → WeierstrassCurve (integralPart O.toSubring L))
      (v : I → VariableChange (integralPart O.toSubring L))
      (Q d : I → (Matrix (Fin 2) (Fin 2) M)ˣ),
      ∀ i, TransportIntegralLine O L M (Y i) (β i) (V i) (v i) (Q i) (d i) ∧
        ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
          Z.map (residue _) = (Y i).map (ResidueField.map α) →
          ∃! A, TransportIntegralAction O ι α (Y i) (β i) Z A := by
  apply transport_integral_family hπ O ι α hvα _ L₀ Y β rat ns
  intro k hk V hv T Z hz a eq _ graph
  by_cases hn : ∀ n : ℤ, a ≠ (n : AddMonoid.End Z.toAffine.Point)
  · exact single k hk V hv T Z a eq hn graph
  push Not at hn
  obtain ⟨m,rfl⟩ := hn
  exact descend72ScalarN7 p O V T (algebraMap k (ResidueField O)) Z eq m graph
#print axioms descend72FamilyN7
end Q484.Crystal
