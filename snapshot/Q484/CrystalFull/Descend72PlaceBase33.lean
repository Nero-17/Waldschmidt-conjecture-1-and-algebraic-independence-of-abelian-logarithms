import Q484.CrystalFull.Descend72PlaceActual32
import Q484.CrystalFull.TransportIntegralPlace
import Q484.CrystalFull.Descend72IntegralN7
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72PlaceBase33

    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (ι : F →+* K)
    [CharP (ResidueField (transportIntegralPlace ι)) p] [Algebra (ZMod p) (ResidueField (transportIntegralPlace ι))]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField (transportIntegralPlace ι))]
    [DecidableEq (ResidueField (transportIntegralPlace ι))] [Infinite (ResidueField (transportIntegralPlace ι))]
    {J : Type} [Field J] [CharZero J] [IsAlgClosed J] [DecidableEq J] [Algebra F J]
    (C : ValuationSubring J)
    (hb : (transportIntegralPlace ι) = C.comap (algebraMap F J)) 
    
    [CharP (ResidueField C) p] [Algebra (ZMod p) (ResidueField C)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField C)]
    (basis : Deuring72MilneBasis.{0} 0)
    [DecidableEq ℂ] (g : J ≃+* ℂ)
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (lift : ∀ (τ : ResidueField C ≃+* ResidueField (transportIntegralPlace ι)) (t : C →+* ResidueField (transportIntegralPlace ι)),
      t = τ.toRingHom.comp (residue C) → IsLocalHom t →
      ∀ (Y : WeierstrassCurve (ResidueField (transportIntegralPlace ι))) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a →
      (∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point)) →
      ∃ U : WeierstrassCurve C, ∃ _ : U.IsElliptic, U.map t = Y ∧
        ∃ E : WeierstrassCurve J, ∃ he : E.IsElliptic, letI := he
        U.map C.toSubring.subtype = E ∧ 
        ∃ r : E.toAffine.Point →+ Y.toAffine.Point,
          Function.Surjective r ∧ TracePointResidue (B := ↥C) C.toSubring.subtype t E Y r ∧
          ∃ b : AddMonoid.End E.toAffine.Point, TraceRationalMap b ∧
            ∀ x, r (b x) = a (r x))
    {I : Type*} [Finite I] (L₀ : IntermediateField ℚ F) [FiniteDimensional ℚ L₀]
    (Y : I → WeierstrassCurve (ResidueField (transportIntegralPlace ι))) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)) :
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧ L₀ ≤ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : I → WeierstrassCurve (integralPart (transportIntegralPlace ι).toSubring L))
      (v : I → VariableChange (integralPart (transportIntegralPlace ι).toSubring L))
      (Q d : I → (Matrix (Fin 2) (Fin 2) M)ˣ),
      ∀ i, TransportIntegralLine (transportIntegralPlace ι) L M (Y i) (β i) (V i) (v i) (Q i) (d i) ∧
        ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
          Z.map (residue _) = (Y i).map (ResidueField.map (transportIntegralEmbedding ι)) →
          ∃! A, TransportIntegralAction (transportIntegralPlace ι) ι (transportIntegralEmbedding ι) (Y i) (β i) Z A := by
  exact descend72PlaceActual32 (transportIntegralPlace ι) ι (transportIntegralEmbedding ι)
    (transportIntegralEmbedding_comp ι) C hb basis g cm lift L₀ Y β rat ns

#print axioms descend72PlaceBase33
end Q484.Crystal