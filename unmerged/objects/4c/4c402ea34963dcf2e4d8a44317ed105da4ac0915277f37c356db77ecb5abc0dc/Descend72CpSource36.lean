import Q484.CrystalFull.Descend72CpComplex35
import Q484.CrystalFull.Descend72CardUpper34
import Q484.CrystalFull.Descend72Algebraic35
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72CpSource36 {p : ℕ} [Fact p.Prime]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall ℂ_[p])}) (traceTransportBall ℂ_[p])]
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    [Countable F] [Algebra F ℂ_[p]] [DecidableEq ℂ_[p]]
    [CharP (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p]))) p] [Algebra (ZMod p) (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p])))]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p])))]
    [DecidableEq (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p])))] [Infinite (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p])))]
    [CharP (ResidueField (traceTransportBall ℂ_[p])) p] [Algebra (ZMod p) (ResidueField (traceTransportBall ℂ_[p]))]
    (basis : Deuring72MilneBasis.{0} 0)
    [DecidableEq ℂ]
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (lift : ∀ (τ : ResidueField (transportIntegralPlace (RingHom.id ℂ_[p])) ≃+* ResidueField (transportIntegralPlace (algebraMap F ℂ_[p]))) (t : (transportIntegralPlace (RingHom.id ℂ_[p])) →+* ResidueField (transportIntegralPlace (algebraMap F ℂ_[p]))),
      t = τ.toRingHom.comp (residue (transportIntegralPlace (RingHom.id ℂ_[p]))) → IsLocalHom t →
      ∀ (Y : WeierstrassCurve (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p])))) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a →
      (∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point)) →
      ∃ U : WeierstrassCurve (transportIntegralPlace (RingHom.id ℂ_[p])), ∃ _ : U.IsElliptic, U.map t = Y ∧
        ∃ E : WeierstrassCurve ℂ_[p], ∃ he : E.IsElliptic, letI := he
        U.map (transportIntegralPlace (RingHom.id ℂ_[p])).toSubring.subtype = E ∧ 
        ∃ r : E.toAffine.Point →+ Y.toAffine.Point,
          Function.Surjective r ∧ TracePointResidue (B := ↥(transportIntegralPlace (RingHom.id ℂ_[p]))) (transportIntegralPlace (RingHom.id ℂ_[p])).toSubring.subtype t E Y r ∧
          ∃ b : AddMonoid.End E.toAffine.Point, TraceRationalMap b ∧
            ∀ x, r (b x) = a (r x))
    {I : Type*} [Finite I] (L₀ : IntermediateField ℚ F) [FiniteDimensional ℚ L₀]
    (Y : I → WeierstrassCurve (ResidueField (transportIntegralPlace (algebraMap F ℂ_[p])))) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)) :
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧ L₀ ≤ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : I → WeierstrassCurve (integralPart (transportIntegralPlace (algebraMap F ℂ_[p])).toSubring L))
      (v : I → VariableChange (integralPart (transportIntegralPlace (algebraMap F ℂ_[p])).toSubring L))
      (Q d : I → (Matrix (Fin 2) (Fin 2) M)ˣ),
      ∀ i, TransportIntegralLine (transportIntegralPlace (algebraMap F ℂ_[p])) L M (Y i) (β i) (V i) (v i) (Q i) (d i) ∧
        ∀ Z : WeierstrassCurve (traceTransportBall ℂ_[p]), [Z.IsElliptic] →
          Z.map (residue _) = (Y i).map (ResidueField.map (transportIntegralEmbedding (algebraMap F ℂ_[p]))) →
          ∃! A, TransportIntegralAction (transportIntegralPlace (algebraMap F ℂ_[p])) (algebraMap F ℂ_[p]) (transportIntegralEmbedding (algebraMap F ℂ_[p])) (Y i) (β i) Z A := by
  letI : CharP (ResidueField (transportIntegralPlace (RingHom.id ℂ_[p]))) p :=
    inferInstanceAs (CharP (ResidueField (traceTransportBall ℂ_[p])) p)
  letI : Algebra (ZMod p) (ResidueField (transportIntegralPlace (RingHom.id ℂ_[p]))) :=
    inferInstanceAs (Algebra (ZMod p) (ResidueField (traceTransportBall ℂ_[p])))
  letI : Algebra.IsAlgebraic (ZMod p) (ResidueField (transportIntegralPlace (RingHom.id ℂ_[p]))) :=
    descend72Algebraic35 F p
  exact descend72CpComplex35 (p:=p) (F:=F) (descend72CardUpper34 F p)
    basis cm lift L₀ Y β rat ns

#print axioms descend72CpSource36
end Q484.Crystal
