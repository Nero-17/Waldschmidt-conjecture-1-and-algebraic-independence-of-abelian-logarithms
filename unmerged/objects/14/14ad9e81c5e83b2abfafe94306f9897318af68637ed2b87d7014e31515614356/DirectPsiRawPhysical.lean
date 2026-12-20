import Q484.SignedFull.DirectPsiRawField
namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.HeightGrid MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (c t : I → F)
    (row col : J → I) (S : PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option maxHeartbeats 1800000

def rawPsiField (i : Fin d) : PsiGenerator I J → MvPolynomial (PsiGenerator I J) F :=
  let v := chosenPhysicalTangent (n:F) (Pi.single (e i) 1)
  fun j => match j with
  | .inl (.inl _) => C (v .scalar)
  | .inl (.inr (.inl (a,r))) =>
    let dx := C (v (chosenAxis a 0))
    ![X (.inl (.inr (.inl (a,1))))*dx + C (v (chosenAxis a 1)),
      X (.inl (.inr (.inl (a,2))))*dx,
      (C 6*X (.inl (.inr (.inl (a,1))))^2-C (g₂/2))*dx] r
  | .inl (.inr (.inr (b,s))) =>
    let L := (X (.inl (.inr (.inl (.inl (row b),2)))) - C (t (col b))) *
      X (.inr b) * C (2:F)⁻¹
    let D := C (v (.center b)) + L*C (v (.log (row b) 0))
    X (.inl (.inr (.inr (b,s)))) * (if s then D else -D)
  | .inr b => -(X (.inr b))^2 * X (.inl (.inr (.inl (.inl (row b),2)))) * C (v (.log (row b) 0))

theorem rawPsiTangent (i : Fin d) (a : Col I J) :
    σ (chosenPhysicalTangent (n:F) (Pi.single (e i) 1) a) =
    chosenPhysicalTangent (σ (n:F)) (Pi.single (e i) 1) a := by
  cases a <;> simp [chosenPhysicalTangent,Pi.single_apply,apply_ite σ]

open MvPowerSeries in
theorem rawPsiInverse (f : MvPowerSeries (Fin d) K) (h : constantCoeff f ≠ 0) (i : Fin d) :
    MvPowerSeries.pderiv i f⁻¹ = -(f⁻¹)^2 * MvPowerSeries.pderiv i f := by
  have eq := MvPowerSeries.mul_inv_cancel f h
  have he := congrArg (MvPowerSeries.pderiv i) eq
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.map_one_eq_zero] at he
  calc
    _ = (f*f⁻¹)*MvPowerSeries.pderiv i f⁻¹ := by rw [eq,one_mul]
    _ = f⁻¹ * (f*MvPowerSeries.pderiv i f⁻¹) := by ring
    _ = _ := by rw [eq_neg_of_add_eq_zero_left he]; ring

#print axioms rawPsiInverse
end
end Q484.Signed.Direct
