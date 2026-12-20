import Q484.CrystalFull.TransportIntegralAt
open Q484.JointCrystal
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_integral_targets
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (ι : F →+* K) [DecidableEq (ResidueField (transportIntegralPlace ι))] :
    let O := transportIntegralPlace ι
    let α := transportIntegralEmbedding ι
    ∀ (deuring : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme F p Y a)
    {I : Type*} [Finite I] (L₀ : IntermediateField ℚ F) [FiniteDimensional ℚ L₀]
    (Y : I → WeierstrassCurve (ResidueField O)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point))
    (Z : I → WeierstrassCurve (traceTransportBall K)) [∀ i, (Z i).IsElliptic]
    (red : ∀ i, (Z i).map (residue _) = (Y i).map (ResidueField.map α)),
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧ L₀ ≤ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : I → WeierstrassCurve (integralPart O.toSubring L))
      (v : I → VariableChange (integralPart O.toSubring L))
      (Q d : I → (Matrix (Fin 2) (Fin 2) M)ˣ),
    ∃ A C : I → Matrix (Fin 2) (Fin 2) K, ∀ i,
      let j := (integralPart O.toSubring L).subtype
      let H := ((v i).map j • (V i).map j).map α
      TransportIntegralLine O L M (Y i) (β i) (V i) (v i) (Q i) (d i) ∧
      TransportIntegralAction O ι α (Y i) (β i) (Z i) (A i) ∧
      (∀ B, TransportIntegralAction O ι α (Y i) (β i) (Z i) B → B = A i) ∧
      TransportLineIntrinsic (Z i) H (C i) ∧
      (∀ B, TransportLineIntrinsic (Z i) H B → B = C i) ∧
      (C i).det = 1 ∧
      (((d i * Q i * (d i)⁻¹).val.map M.val).map ι) * C i = C i * A i := by
  intro O α deuring I _ L₀ _ Y _ β rat ns Z _ red
  obtain ⟨L,hL,inc,M,hM,le,V,v,Q,d,lines⟩ :=
    transport_integral_at (p:=p) ι deuring L₀ Y β rat ns
  have allA := fun i => (lines i).2 (Z i) (red i)
  choose A ha hu using (show ∀ i, ∃ A, TransportIntegralAction O ι α (Y i) (β i) (Z i) A ∧
    ∀ B, TransportIntegralAction O ι α (Y i) (β i) (Z i) B → B = A from allA)
  have allC := fun i => ha i (lines i).1
  choose C hc hd he using allC
  refine ⟨L,hL,inc,M,hM,le,V,v,Q,d,A,C,fun i => ⟨(lines i).1,ha i,hu i,hc i,?_,hd i,he i⟩⟩
  intro B hb
  apply hb.unique (hc i) ((red i).trans ((lines i).1.reduction α).1.symm) (p:K)
  · exact Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  · rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
#print axioms transport_integral_targets
end Q484.Crystal
