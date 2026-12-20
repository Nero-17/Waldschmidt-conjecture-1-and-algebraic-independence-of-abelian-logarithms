import Q484.CrystalFull.TransportIntegralLineUnique
namespace Q484.JointCrystal
open Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem entry75LineUnique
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
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (Z : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic]
    (hz : Z.map (residue _) = Y.map (ResidueField.map α))
    (G : Matrix (Fin 2) (Fin 2) K)
    (hg : TransportLineIntrinsic Z ((v.map (integralPart O.toSubring L).subtype •
      V.map (integralPart O.toSubring L).subtype).map α) G) :
    (∃! A, TransportIntegralAction O ι α Y ψ Z A) ∧
    ∀ A, TransportIntegralAction O ι α Y ψ Z A ↔
      A = G⁻¹ * ((d * Q * d⁻¹).val.map M.val).map ι * G := by
  have uniq := transport_integral_line_unique hπ O ι α hvα Y ψ rat ne left Z hz
  have same := hz.trans (left.reduction α).1.symm
  have hne : (p:K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hp : ‖(p:K)‖ < 1 := by
    rw [hπ]
    have h : (1:ℝ) < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0:ℝ) < 1) h
  have identify (A) (ha : TransportIntegralAction O ι α Y ψ Z A) :
      A = G⁻¹ * ((d * Q * d⁻¹).val.map M.val).map ι * G := by
    obtain ⟨C,hc,det,inter⟩ := ha left
    have eq := hc.unique hg same (p:K) hne hp
    subst C
    rw [Matrix.mul_assoc, inter, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul G
      (by rw [det]; exact isUnit_one), Matrix.one_mul]
  refine ⟨uniq,fun A => ⟨identify A,?_⟩⟩
  intro eq
  obtain ⟨X,hX,_⟩ := uniq
  rw [eq, ← identify X hX]
  exact hX

#print axioms entry75LineUnique
theorem entry75LineUniqueDiag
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
    (left : TransportIntegralLine O L M Y ψ V v Q d)
    (Z : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic]
    (hz : Z.map (residue _) = Y.map (ResidueField.map α))
    (G : Matrix (Fin 2) (Fin 2) K)
    (hg : TransportLineIntrinsic Z ((v.map (integralPart O.toSubring L).subtype •
      V.map (integralPart O.toSubring L).subtype).map α) G)
    (w : VariableChange F)
    (hd : d.val.map M.val = !![(w.u:F),0;0,(↑w.u⁻¹:F)])
    (hi : d.inv.map M.val = !![(↑w.u⁻¹:F),0;0,(w.u:F)]) :
    (∃! A, TransportIntegralAction O ι α Y ψ Z A) ∧
    ∀ A, TransportIntegralAction O ι α Y ψ Z A ↔
      A = G⁻¹ * (!![(w.u:F),0;0,(↑w.u⁻¹:F)] * Q.val.map M.val *
        !![(↑w.u⁻¹:F),0;0,(w.u:F)]).map ι * G := by
  obtain ⟨unique,characterize⟩ := entry75LineUnique hπ O ι α hvα Y ψ rat ne left Z hz G hg
  refine ⟨unique,?_⟩
  intro A
  rw [characterize A]
  change (A = G⁻¹ * ((d.val * Q.val * d.inv).map M.val).map ι * G) ↔ _
  rw [← hd, ← hi]
  simp only [Matrix.map_mul]

#print axioms entry75LineUniqueDiag
end Q484.JointCrystal
