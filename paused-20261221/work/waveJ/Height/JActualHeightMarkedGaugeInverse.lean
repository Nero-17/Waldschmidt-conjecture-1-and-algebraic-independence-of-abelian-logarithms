import JActualHeightMarkedGauge
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing WeierstrassCurve
set_option maxHeartbeats 4500000
variable {F K : Type} [Field F] [CharZero F] [DecidableEq F] [NormedField K] [IsUltrametricDist K]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]

theorem actualMarkedGaugeInverse (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    (L M : IntermediateField ℚ F)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic] (ψ : AddMonoid.End Y.toAffine.Point)
    (V : WeierstrassCurve (integralPart O.toSubring L))
    (v : VariableChange (integralPart O.toSubring L))
    (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ) (line : TransportIntegralLine O L M Y ψ V v Q d) :
    let j := (integralPart O.toSubring L).subtype
    let w := v.map j
    let f := (traceTransportBall K).subtype
    let u := f (α (w.u : O))
    let z := f (α (↑w.u⁻¹ : O))
    let D : Matrix (Fin 2) (Fin 2) K := !![u,0;0,z]
    let C : Matrix (Fin 2) (Fin 2) K := !![z,0;0,u]
    D * C = 1 ∧ C * D = 1 ∧
      ∀ T : Matrix (Fin 2) (Fin 2) K,
        ((d * Q * d⁻¹).val.map M.val).map ι = T ↔
          (Q.val.map M.val).map ι = C * T * D := by
  intro j w f u z D C
  have uz : u * z = 1 := by
    change f (α (w.u : O)) * f (α (↑w.u⁻¹ : O)) = 1
    rw [← map_mul, ← map_mul, (show (w.u : O) * (↑w.u⁻¹ : O) = 1 from w.u.val_inv), map_one, map_one]
  have zu : z * u = 1 := (mul_comm _ _).trans uz
  have dc : D * C = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [D,C,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,uz,zu]
  have cd : C * D = 1 := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [D,C,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,uz,zu]
  have eq : ((d * Q * d⁻¹).val.map M.val).map ι =
      D * (Q.val.map M.val).map ι * C := actualMarkedGauge O ι α hvα L M Y ψ V v Q d line
  refine ⟨dc,cd,?_⟩
  intro T
  rw [eq]
  constructor
  · intro h
    rw [← h, ← mul_assoc C (D * _) C, ← mul_assoc C D, cd, one_mul, mul_assoc, cd, mul_one]
  · intro h
    rw [h, ← mul_assoc D (C * _) D, ← mul_assoc D C, dc, one_mul, mul_assoc, dc, mul_one]
end Q484.Crystal

