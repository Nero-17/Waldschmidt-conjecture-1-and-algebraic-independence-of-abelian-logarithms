import Q484.CrystalFull.TransportIntegralNaturalAt
open Q484.JointCrystal
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_line_reverse {k : Type} [Field k]
    {T A B : Matrix (Fin 2) (Fin 2) k}
    (hdet : T.det = 1) (hinter : B*T=T*A) :
    (T⁻¹).det = 1 ∧ T⁻¹*T = 1 ∧ T*T⁻¹ = 1 ∧ A*T⁻¹ = T⁻¹*B := by
  have hu : IsUnit T.det := hdet.symm ▸ isUnit_one
  have h₁ := Matrix.nonsing_inv_mul T hu
  have h₂ := Matrix.mul_nonsing_inv T hu
  refine ⟨by rw [Matrix.det_nonsing_inv,hdet,Ring.inverse_one],h₁,h₂,?_⟩
  calc
    A*T⁻¹ = T⁻¹*(T*A)*T⁻¹ := by rw [← mul_assoc,h₁,one_mul]
    _ = T⁻¹*B := by rw [← hinter,← mul_assoc,mul_assoc (T⁻¹*B),h₂,mul_one]

#print axioms transport_line_reverse

theorem transport_integral_reverse_at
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
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)),
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧ L₀ ≤ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : I → WeierstrassCurve (integralPart O.toSubring L))
      (v : I → VariableChange (integralPart O.toSubring L))
      (Q d : I → (Matrix (Fin 2) (Fin 2) M)ˣ),
      ∀ i, TransportIntegralLine O L M (Y i) (β i) (V i) (v i) (Q i) (d i) ∧

        ∀ (Z Z' : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic] [Z'.IsElliptic],
          Z.map (residue _) = (Y i).map (ResidueField.map α) →
          Z'.map (residue _) = (Y i).map (ResidueField.map α) →
          ∃ A B : Matrix (Fin 2) (Fin 2) K,
            TransportIntegralAction O ι α (Y i) (β i) Z A ∧
            TransportIntegralAction O ι α (Y i) (β i) Z' B ∧
            (∀ U, TransportIntegralAction O ι α (Y i) (β i) Z U → U = A) ∧
            (∀ U, TransportIntegralAction O ι α (Y i) (β i) Z' U → U = B) ∧
            ∃ T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z Z' T ∧
              T.det = 1 ∧ B * T = T * A ∧
              (∀ U, TransportLineIntrinsic Z Z' U → U = T) ∧ (T⁻¹).det = 1 ∧ T⁻¹*T = 1 ∧ T*T⁻¹ = 1 ∧ A*T⁻¹ = T⁻¹*B := by
  intro O α deuring I _ L₀ _ Y _ β rat ns
  obtain ⟨L,hL,inc,M,hM,le,V,v,Q,d,lines⟩ :=
    transport_integral_natural_at (p:=p) ι deuring L₀ Y β rat ns
  refine ⟨L,hL,inc,M,hM,le,V,v,Q,d,fun i => ⟨(lines i).1,?_⟩⟩
  intro Z Z' _ _ hz hz'
  obtain ⟨A,B,ha,hb,ua,ub,T,ht,det,nat,unique⟩ := (lines i).2 Z Z' hz hz'
  exact ⟨A,B,ha,hb,ua,ub,T,ht,det,nat,unique,transport_line_reverse det nat⟩

#print axioms transport_integral_reverse_at
end Q484.Crystal
