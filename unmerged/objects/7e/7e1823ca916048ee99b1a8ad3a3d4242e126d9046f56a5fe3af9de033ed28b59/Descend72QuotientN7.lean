import Q484.CrystalFull.Descend72IntegralN7
import Q484.CrystalFull.Deuring72NeronBase
import Q484.CrystalFull.Deuring72QuotientAction
import Q484.CrystalFull.Deuring72RedEquiv
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72QuotientN7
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
    (τ : ResidueField C ≃+* ResidueField O) (te : t = τ.toRingHom.comp (residue C))
    (quot : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a →
      (∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point)) →
      ∃ U N : WeierstrassCurve C, ∃ hu : U.IsElliptic, ∃ hn : N.IsElliptic,
        letI := hu
        letI := hn
        U.map t = Y ∧ N.map t = Y ∧
        ∃ (w : VariableChange C) (m : ℤ)
          (q : (U.map C.toSubring.subtype).toAffine.Point →+ (N.map C.toSubring.subtype).toAffine.Point),
          w.map t = 1 ∧ w • N = U ∧ TraceRationalMap q ∧
          ∀ (u : (U.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point)
            (r : (N.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point),
            TracePointResidue (B := ↥C) C.toSubring.subtype t (U.map C.toSubring.subtype) Y u →
            TracePointResidue (B := ↥C) C.toSubring.subtype t (N.map C.toSubring.subtype) Y r →
            ∀ x, r (q x) = a (u x) + m • u x)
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
  apply descend72IntegralN7 hπ O ι α hvα C hb t compat basis g cm _ L₀ Y β rat ns
  intro D hD a ra na
  obtain ⟨U,N,hu,hn,sy,sd,w,m,q,ht,he,rq,act⟩ := quot D a ra na
  letI := hu
  letI := hn
  obtain ⟨u,sur,ru⟩ := deuring72_red_equiv C τ U (U.map C.toSubring.subtype) D rfl (te ▸ sy)
  obtain ⟨r,_,rv⟩ := deuring72_red_equiv C τ N (N.map C.toSubring.subtype) D rfl (te ▸ sd)
  rw [← te] at ru rv
  refine ⟨U,hu,sy,U.map C.toSubring.subtype,inferInstance,rfl,u,sur,ru,?_⟩
  refine deuring72_quotient_action C t _ _ D u r ru rv a m q rq (act u r ru rv) w ht ?_
  exact (deuring72_change_base C.toSubring.subtype w N).symm.trans (congrArg (fun W : WeierstrassCurve C => W.map C.toSubring.subtype) he)
#print axioms descend72QuotientN7
end Q484.Crystal


