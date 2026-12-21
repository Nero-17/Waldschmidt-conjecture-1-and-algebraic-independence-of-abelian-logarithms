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

omit [Fact p.Prime] [NormedAlgebra ℚ_[p] K] in
theorem exceptionDeuringSelfN6 {R : WeierstrassCurve (traceTransportBall K)}
    {T : M₂} (h : TransportLineIntrinsic R R T) : T = 1 := by
  have z := h 0 0 (by simp) (by simp)
  obtain ⟨_,L,conv,eq,init,_⟩ := z
  rw [← eq, ← init]
  ext i j
  change (∑' n, jetEndpointTerm (0 : K) (L i j) n) = PowerSeries.constantCoeff (L i j)
  rw [tsum_eq_single 0]
  · simp [jetEndpointTerm,PowerSeries.coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [jetEndpointTerm,zero_pow hn]

theorem exceptionDeuringThreeN6
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (ι : F →+* K) [DecidableEq (ResidueField (transportIntegralPlace ι))] :
    let O := transportIntegralPlace ι
    let α := transportIntegralEmbedding ι
    ∀ (deuring : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme F p Y a)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (β : Fin 3 → AddMonoid.End Y.toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End Y.toAffine.Point))
    (R : WeierstrassCurve (traceTransportBall K)) [R.IsElliptic]
    (hr : R.map (residue _) = Y.map (ResidueField.map α))
    (ρ : Fin 3 → M₂) (act : ∀ i, TransportIntegralAction O ι α Y (β i) R (ρ i)),
    TransportLineIntrinsic R R 1 ∧
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : Fin 3 → WeierstrassCurve (integralPart O.toSubring L))
      (v : Fin 3 → VariableChange (integralPart O.toSubring L))
      (Q d : Fin 3 → (Matrix (Fin 2) (Fin 2) M)ˣ) (C : Fin 3 → M₂),
      ∀ i, TransportIntegralLine O L M Y (β i) (V i) (v i) (Q i) (d i) ∧
        let j := (integralPart O.toSubring L).subtype
        let H := ((v i).map j • (V i).map j).map α
        TransportLineIntrinsic R H (C i) ∧ (C i).det = 1 ∧
        (((d i * Q i * (d i)⁻¹).val.map M.val).map ι) * C i = C i * ρ i := by
  intro O α deuring Y _ β rat ns R _ hr ρ act
  obtain ⟨L,hL,_,M,hM,le,V,v,Q,d,lines⟩ :=
    transport_integral_reverse_at (p:=p) ι deuring (⊥ : IntermediateField ℚ F)
      (fun _ : Fin 3 => Y) β rat ns
  obtain ⟨_,_,_,_,_,_,T,ht,_⟩ := (lines 0).2 R R hr hr
  have one := exceptionDeuringSelfN6 ht
  rw [one] at ht
  choose C hc using fun i => act i (lines i).1
  exact ⟨ht,L,hL,M,hM,le,V,v,Q,d,C,fun i => ⟨(lines i).1,hc i⟩⟩

#print axioms exceptionDeuringThreeN6
end Q484.Crystal
