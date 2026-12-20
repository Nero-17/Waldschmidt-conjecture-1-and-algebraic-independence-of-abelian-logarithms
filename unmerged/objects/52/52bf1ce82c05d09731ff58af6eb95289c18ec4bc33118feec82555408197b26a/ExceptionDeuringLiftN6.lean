import Q484.Crystal.ExceptionDeuringArrowsN6
import Q484.Crystal.ExceptionNeroFirstLiftIntrinsic
import Q484.CrystalFull.TransportIntegralNaturalAt
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Q484.CrystalFull WeierstrassCurve Q484.JointCrystal
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem firstDeuringLiftN6
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (ι : F →+* K) [DecidableEq (ResidueField (transportIntegralPlace ι))] :
    let O := transportIntegralPlace ι
    let α := transportIntegralEmbedding ι
    ∀ (deuring : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme F p Y a)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    {S : Type} [Ring S] (ιS : S →+* AddMonoid.End Y.toAffine.Point)
    (inj : Function.Injective ιS) (ρ : S →+* M₂) (d j : S) (w a : K)
    (hw : w ≠ 0) (ha : a ≠ 0)
    (hD : ρ d = !![w,0;0,-w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (R : WeierstrassCurve (traceTransportBall K)) [R.IsElliptic]
    (hr : R.map (residue _) = Y.map (ResidueField.map α)),
    let β := fun i => firstQuotientArrow d j (firstThreeAddress i)
    (∀ i, TraceRationalMap (ιS (β i))) →
    (∀ i, TransportIntegralAction O ι α Y (ιS (β i)) R (ρ (β i))) →
    (∀ (U : M₂), U⁻¹ * 1 = ρ (firstQuotientArrow d j 1) * U⁻¹) ∧
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : Fin 3 → WeierstrassCurve (integralPart O.toSubring L))
      (v : Fin 3 → VariableChange (integralPart O.toSubring L))
      (Q D : Fin 3 → (Matrix (Fin 2) (Fin 2) M)ˣ) (C : Fin 3 → M₂),
      ∀ i, TransportIntegralLine O L M Y (ιS (β i)) (V i) (v i) (Q i) (D i) ∧
        let t := (integralPart O.toSubring L).subtype
        let H := ((v i).map t • (V i).map t).map α
        let X := ((D i * Q i * (D i)⁻¹).val.map M.val).map ι
        TransportLineIntrinsic R H (C i) ∧ (C i).det = 1 ∧ X * C i = C i * ρ (β i) ∧
        ∀ (Z Z' : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic] [Z'.IsElliptic],
        Z.map (residue _) = Y.map (ResidueField.map α) →
        Z'.map (residue _) = Y.map (ResidueField.map α) →
        ∃ A B : M₂, TransportLineIntrinsic H Z A ∧ TransportLineIntrinsic H Z' B ∧
          A.det = 1 ∧ B.det = 1 ∧ ∀ U U' P : M₂,
          TransportLineIntrinsic R Z U → TransportLineIntrinsic R Z' U' →
          U.det = 1 → U'.det = 1 → P * A = B * X → U'⁻¹ * P = ρ (β i) * U⁻¹ := by
  intro O α deuring Y _ S _ ιS inj ρ d j w a hw ha hD hJ R _ hr β rat act
  obtain ⟨hid,L,hL,M,hM,le,V,v,Q,D,C,lines⟩ :=
    firstDeuringArrowsN6 (p:=p) ι deuring Y ιS inj ρ d j w a hw ha hD hJ R hr rat act
  refine ⟨fun U => by rw [hid.2.1, mul_one, one_mul],L,hL,M,hM,le,V,v,Q,D,C,?_⟩
  intro i
  obtain ⟨left,hc,dc,eq⟩ := lines i
  refine ⟨left,hc,dc,eq,?_⟩
  intro Z Z' _ _ hz hz'
  have ne : ιS (β i) ≠ 0 := by
    intro e
    apply firstThreeNonScalar ρ d j w a hw ha hD hJ i 0
    rw [Int.cast_zero]
    exact inj (e.trans (map_zero ιS).symm)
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
  let t := (integralPart O.toSubring L).subtype
  let H := ((v i).map t • (V i).map t).map α
  have hh : H.map (residue _) = Y.map (ResidueField.map α) := (left.reduction α).1
  letI : H.IsElliptic := (left.reduction α).2.1
  have nat := transport_integral_naturality hπ O ι α (transportIntegralEmbedding_comp ι)
    Y (ιS (β i)) (rat i) ne left
  obtain ⟨_,_,_,_,_,_,A,ha',da,_⟩ := nat H Z hh hz
  obtain ⟨_,_,_,_,_,_,B,hb,db,_⟩ := nat H Z' hh hz'
  refine ⟨A,B,ha',hb,da,db,?_⟩
  intro U U' P src dst du du' sel
  exact firstLiftIntrinsic hπ O ι α (transportIntegralEmbedding_comp ι) Y (ιS (β i))
    (rat i) ne left R H Z hr hh hz Z' hz' U U' A B (C i) (ρ (β i)) P
    src dst du du' ha' hb hc eq sel

#print axioms firstDeuringLiftN6
end Q484.Crystal.NeroFirstCopy
