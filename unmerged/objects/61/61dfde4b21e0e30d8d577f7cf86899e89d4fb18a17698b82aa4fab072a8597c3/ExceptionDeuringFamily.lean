import Q484.CrystalFull.TransportIntegralReverseAt
open Q484.JointCrystal
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Lift each quaternion separately; uniqueness then gives simultaneous
intertwining for the prescribed short comparison on every moving model. -/
theorem exceptionDeuringFamily
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (ι : F →+* K) [DecidableEq (ResidueField (transportIntegralPlace ι))] :
    let O := transportIntegralPlace ι
    let α := transportIntegralEmbedding ι
    ∀ (deuring : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme F p Y a)
    {I J : Type} [Finite I]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (β : I → AddMonoid.End Y.toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End Y.toAffine.Point))
    (R : WeierstrassCurve (traceTransportBall K)) [R.IsElliptic]
    (Z : J → WeierstrassCurve (traceTransportBall K)) [∀ j, (Z j).IsElliptic]
    (hr : R.map (residue _) = Y.map (ResidueField.map α))
    (hz : ∀ j, (Z j).map (residue _) = Y.map (ResidueField.map α))
    (S : J → M₂) (hs : ∀ j, TransportLineIntrinsic R (Z j) (S j)),
    ∃ (A : I → M₂) (B : J → I → M₂),
      (∀ i, TransportIntegralAction O ι α Y (β i) R (A i)) ∧
      (∀ j i, TransportIntegralAction O ι α Y (β i) (Z j) (B j i)) ∧
      ∀ j i, ((S j)⁻¹).transpose * (A i).transpose =
        (B j i).transpose * ((S j)⁻¹).transpose := by
  intro O α deuring I J _ Y _ β rat ns R _ Z _ hr hz S hs
  obtain ⟨L,hL,inc,M,hM,le,V,v,Q,d,lines⟩ :=
    transport_integral_reverse_at (p:=p) ι deuring (⊥ : IntermediateField ℚ F)
      (fun _ : I => Y) β rat ns
  have hA (i : I) : ∃ a, TransportIntegralAction O ι α Y (β i) R a := by
    obtain ⟨a,b,ha,_⟩ := (lines i).2 R R hr hr
    exact ⟨a,ha⟩
  choose A ha using hA
  have hB (j : J) (i : I) : ∃ b,
      TransportIntegralAction O ι α Y (β i) (Z j) b ∧
      ((S j)⁻¹).transpose * (A i).transpose = b.transpose * ((S j)⁻¹).transpose := by
    obtain ⟨a,b,_,hb,ua,ub,T,_,_,_,ut,_,_,_,eq⟩ := (lines i).2 R (Z j) hr (hz j)
    refine ⟨b,hb,?_⟩
    rw [ua _ (ha i),ut _ (hs j),← Matrix.transpose_mul,← Matrix.transpose_mul,eq]
  choose B hb h using hB
  exact ⟨A,B,ha,hb,h⟩

#print axioms exceptionDeuringFamily
end Q484.Crystal
