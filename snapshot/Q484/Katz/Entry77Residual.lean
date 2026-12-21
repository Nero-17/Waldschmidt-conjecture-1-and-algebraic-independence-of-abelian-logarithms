import Q484.CrystalFull.LocalAlgebraic
import Q484.CrystalFull.JetModelBall
import Q484.CrystalFull.JetModelFive

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull IsLocalRing Polynomial
set_option maxHeartbeats 1200000
variable (p : ℕ) [Fact p.Prime] {K L : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    [Algebra (ZMod p) (ResidueField (traceTransportBall K))]

theorem entry77ResidualPoint (x : traceTransportBall K)
    (alg : IsAlgebraic ℤ (x : K)) :
    IsAlgebraic (ZMod p) (residue (traceTransportBall K) x) := by
  obtain ⟨f,hf,he⟩ := alg
  have van : aeval x f.primPart = 0 := by
    apply (show Function.Injective (traceTransportBall K).subtype from Subtype.val_injective)
    have eq : (algebraMap ℤ K).comp (RingHom.id ℤ) =
        (traceTransportBall K).subtype.comp (algebraMap ℤ (traceTransportBall K)) := by ext; simp
    rw [map_aeval_eq_aeval_map eq,Polynomial.map_id,map_zero]
    exact aeval_primPart_eq_zero hf he
  let φ := algebraMap ℤ (ZMod p)
  refine ⟨f.primPart.map φ,?_,?_⟩
  · intro hz
    have hd : f.primPart.contentIdeal ≤ RingHom.ker φ := by
      rw [contentIdeal_def, Ideal.span_le]
      intro a ha
      obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp (show a ∈ f.primPart.coeffs from ha)
      rw [SetLike.mem_coe,RingHom.mem_ker,← coeff_map,hz,coeff_zero]
    rw [(isPrimitive_iff_contentIdeal_eq_top f.primPart).mp f.isPrimitive_primPart] at hd
    have h1 : φ 1 = 0 := hd (show (1 : ℤ) ∈ (⊤ : Ideal ℤ) from trivial)
    exact one_ne_zero ((map_one φ).symm.trans h1)
  · have eq : (algebraMap (ZMod p) (ResidueField (traceTransportBall K))).comp φ =
        (residue (traceTransportBall K)).comp (algebraMap ℤ (traceTransportBall K)) := by ext; simp
    rw [← map_aeval_eq_aeval_map eq,van,map_zero]

theorem entry77Residual [Field L] [CharZero L] [Algebra.IsAlgebraic ℚ L] [Algebra L K]
    (H : WeierstrassCurve (traceTransportBall K))
    (alg : ∀ i, (traceTransportBall K).subtype (jetModelCoeffs H i) ∈ Set.range (algebraMap L K)) :
    ∀ i, IsAlgebraic (ZMod p) (residue (traceTransportBall K) (jetModelCoeffs H i)) := by
  intro i
  apply entry77ResidualPoint p
  obtain ⟨a,ha⟩ := alg i
  change IsAlgebraic ℤ ((traceTransportBall K).subtype (jetModelCoeffs H i))
  rw [← ha]
  have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have h : IsAlgebraic ℤ a :=
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) a).restrictScalars ℤ
  obtain ⟨f,hf,he⟩ := h
  refine ⟨f,hf,?_⟩
  have eq : (algebraMap ℤ K).comp (RingHom.id ℤ) =
      (algebraMap L K).comp (algebraMap ℤ L) := by ext; simp
  have hz := congrArg (algebraMap L K) he
  rw [map_aeval_eq_aeval_map eq, Polynomial.map_id,map_zero] at hz
  exact hz

#print axioms entry77Residual
end Q484.Katz
