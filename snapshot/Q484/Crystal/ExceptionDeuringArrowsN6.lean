import Q484.Crystal.ExceptionDeuringThreeN6
import Q484.Crystal.ExceptionNeroFirstQuotientAction
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Q484.CrystalFull WeierstrassCurve Q484.JointCrystal
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

def firstThreeAddress : Fin 3 → Fin 4 := ![0,2,3]

theorem firstThreeAddress_iff (i : Fin 4) : i ≠ 1 ↔ ∃ r, firstThreeAddress r = i := by
  fin_cases i <;> decide

theorem firstThreeNonScalar {S K : Type} [Ring S] [Field K] [CharZero K]
    (ρ : S →+* Matrix (Fin 2) (Fin 2) K) (d j : S) (w a : K)
    (hw : w ≠ 0) (ha : a ≠ 0)
    (hD : ρ d = !![w,0;0,-w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (i : Fin 3) (n : ℤ) : firstQuotientArrow d j (firstThreeAddress i) ≠ (n : S) := by
  intro eq
  have h := congrArg (fun t : S => ρ t 0 1) eq
  have hz : (n : Matrix (Fin 2) (Fin 2) K) 0 1 = 0 := by
    rw [← zsmul_one n (R := Matrix (Fin 2) (Fin 2) K), Matrix.smul_apply]; simp [Matrix.one_apply]
  fin_cases i <;> norm_num [firstQuotientArrow,firstThreeAddress,map_ofNat,map_intCast,hz,hD,hJ,
    Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.ofNat_apply,
    Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,ha,hw] at h

variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem firstDeuringArrowsN6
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
    (ιS (firstQuotientArrow d j 1) = 1 ∧ ρ (firstQuotientArrow d j 1) = 1 ∧
      TransportLineIntrinsic R R 1) ∧
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : Fin 3 → WeierstrassCurve (integralPart O.toSubring L))
      (v : Fin 3 → VariableChange (integralPart O.toSubring L))
      (Q D : Fin 3 → (Matrix (Fin 2) (Fin 2) M)ˣ) (C : Fin 3 → M₂),
      ∀ i, TransportIntegralLine O L M Y (ιS (β i)) (V i) (v i) (Q i) (D i) ∧
        let t := (integralPart O.toSubring L).subtype
        let H := ((v i).map t • (V i).map t).map α
        TransportLineIntrinsic R H (C i) ∧ (C i).det = 1 ∧
        (((D i * Q i * (D i)⁻¹).val.map M.val).map ι) * C i = C i * ρ (β i) := by
  intro O α deuring Y _ S _ ιS inj ρ d j w a hw ha hD hJ R _ hr β rat act
  have ns (i : Fin 3) (n : ℤ) : ιS (β i) ≠ (n : AddMonoid.End Y.toAffine.Point) := by
    intro h
    have cast : ιS (n : S) = (n : AddMonoid.End Y.toAffine.Point) := by
      rw [← zsmul_one n (R := S), map_zsmul, map_one]
      exact zsmul_one n (R := AddMonoid.End Y.toAffine.Point)
    exact firstThreeNonScalar ρ d j w a hw ha hD hJ i n (inj (h.trans cast.symm))
  obtain ⟨hid,lines⟩ := exceptionDeuringThreeN6 (p:=p) ι deuring Y
    (fun i => ιS (β i)) rat ns R hr (fun i => ρ (β i)) act
  exact ⟨⟨map_one ιS,map_one ρ,hid⟩,lines⟩

#print axioms firstDeuringArrowsN6
end Q484.Crystal.NeroFirstCopy
