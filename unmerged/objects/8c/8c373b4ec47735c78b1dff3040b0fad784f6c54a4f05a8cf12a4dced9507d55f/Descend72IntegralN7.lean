import Q484.CrystalFull.Descend72FamilyN7
import Q484.CrystalFull.Descend72LocalN7
import Q484.CrystalFull.Deuring72Complex
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72IntegralN7
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    {J : Type} [Field J] [CharZero J] [IsAlgClosed J] [DecidableEq J] [Algebra F J]
    (C : ValuationSubring J)
    (hb : O = C.comap (algebraMap F J)) 
    
    (t : C →+* ResidueField O)
    (compat : ∀ a : O, t ⟨algebraMap F J (a : F),by
        exact (congrArg (fun D : ValuationSubring F => (a : F) ∈ D) hb).mp a.property⟩ = residue O a)
    (basis : Deuring72MilneBasis.{0} 0)
    [DecidableEq ℂ] (g : J ≃+* ℂ)
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (lift : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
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
  apply descend72FamilyN7 hπ O ι α hvα _ L₀ Y β rat ns
  intro k _ V _ T Z _ a eq hn graph
  refine descend72LocalN7 p O C hb t compat basis ?_ V T (algebraMap k (ResidueField O)) Z a eq hn graph
  intro D hD b rb nb
  obtain ⟨U,hU,sy,E,he,ge,r,sur,hr,c,rc,red⟩ := lift D b rb nb
  letI := he
  have nc : ∀ n : ℤ, c ≠ (n : AddMonoid.End E.toAffine.Point) := by
    intro n hc
    apply nb n
    ext y
    obtain ⟨x,rfl⟩ := sur y
    rw [← red,hc,AddMonoid.End.intCast_apply,map_zsmul,AddMonoid.End.intCast_apply]
  exact ⟨U,hU,sy,E,he,ge,deuring72_complex g E c rc nc cm,r,hr,c,rc,red⟩
#print axioms descend72IntegralN7
end Q484.Crystal
