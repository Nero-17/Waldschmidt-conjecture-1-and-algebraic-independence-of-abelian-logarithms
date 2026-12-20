import Q484.CrystalFull.TransportIntegralNaturality
import Q484.CrystalFull.TransportIntegralAt
import Q484.CrystalFull.TransportIntegralScheme
import Q484.CrystalFull.TransportIntegralPlaceChar
import Q484.CrystalFull.TransportIntegralResidue
import Q484.Crystal.TraceTransportBallComplete
open Q484.JointCrystal
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem transport_integral_natural_at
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
              ∀ U, TransportLineIntrinsic Z Z' U → U = T := by
  intro O α deuring I _ L₀ _ Y _ β rat ns
  have hπ : ‖(p:K)‖ = 1/(p:ℝ) := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one,Padic.norm_p,one_div]
  have small : ‖(p:K)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K),norm_algebraMap,norm_one,mul_one]
    exact Padic.norm_p_lt_one
  letI := trace_transport_ball_complete (K:=K) p
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) small
  letI : CharP (ResidueField O) p := transportIntegralPlace_charP ι p small
  letI : Algebra (ZMod p) (ResidueField O) := ZMod.algebra _ _
  obtain ⟨alg,inf⟩ := transport_integral_residue O p

  obtain ⟨L,hL,inc,M,hM,le,V,v,Q,d,lines⟩ :=
    transport_integral_at (p:=p) ι deuring L₀ Y β rat ns
  refine ⟨L,hL,inc,M,hM,le,V,v,Q,d,fun i => ⟨(lines i).1,?_⟩⟩
  have ne : β i ≠ 0 := by
    intro e
    apply ns i 0
    rw [e]
    ext x
    change 0 = (0:ℤ) • x
    exact (zero_zsmul x).symm
  exact transport_integral_naturality hπ O ι α (transportIntegralEmbedding_comp ι)
    (Y i) (β i) (rat i) ne (lines i).1
#print axioms transport_integral_natural_at
end Q484.Crystal
