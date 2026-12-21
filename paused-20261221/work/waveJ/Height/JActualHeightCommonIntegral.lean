import Q484.CrystalFull.TransportIntegralLineUnique
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem actualCommonIntegralTransport
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d) :
    let j := (integralPart O.toSubring L).subtype
    let H := (v.map j • V.map j).map α
    ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
      Z.map (residue _) = Y.map (ResidueField.map α) →
      ∃ B : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H B ∧ B.det = 1 ∧
        (∀ C, TransportLineIntrinsic Z H C → C = B) ∧
        ∀ (φ : AddMonoid.End Y.toAffine.Point), TraceRationalMap φ → φ ≠ 0 →
          ∀ {M' : IntermediateField ℚ F} {Q' d' : (Matrix (Fin 2) (Fin 2) M')ˣ},
          TransportIntegralLine O L M' Y φ V v Q' d' →
          (∃! A, TransportIntegralAction O ι α Y φ Z A) ∧
          ∀ A, TransportIntegralAction O ι α Y φ Z A →
            B⁻¹ * ((d' * Q' * d'⁻¹).val.map M'.val).map ι * B = A := by
  intro j H Z _ hz
  have same : Z.map (residue _) = H.map (residue _) := hz.trans (left.reduction α).1.symm
  obtain ⟨A₀, act₀, _⟩ := transport_integral_line_unique hπ O ι α hvα Y ψ rat ne left Z hz
  obtain ⟨B,hB,det,_⟩ := act₀ left
  have hne : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp : ‖(p:K)‖ < 1 := by
    rw [hπ]
    have h : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) h
  have uniq : ∀ C, TransportLineIntrinsic Z H C → C = B :=
    fun _ hC => hC.unique hB same (p:K) hne hp
  refine ⟨B,hB,det,uniq,?_⟩
  intro φ hφ nφ M' Q' d' right
  refine ⟨transport_integral_line_unique hπ O ι α hvα Y φ hφ nφ right Z hz, ?_⟩
  intro A act
  obtain ⟨C,hC,_,eq⟩ := act right
  rw [uniq C hC] at eq
  rw [Matrix.mul_assoc, eq, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul B (by rw [det]; exact isUnit_one), Matrix.one_mul]
end Q484.Crystal
