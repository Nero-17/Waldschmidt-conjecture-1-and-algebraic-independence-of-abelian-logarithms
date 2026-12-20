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


variable [CompleteSpace K] [IsUltrametricDist K]
open MvPowerSeries in
theorem rawPsiField_eval
    (hne : ∀ j, y (row j) 0 ≠ (σ (c (col j)))⁻¹)
    (ht : ∀ j s i,
      let w := chosenPhysicalMoving σ n g₂ y e (row j)
      let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e i) 1)
      let L := (w 2-MvPowerSeries.C (σ (t (col j)))) *
        (w 1-MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹ * MvPowerSeries.C (2:K)⁻¹
      let D := MvPowerSeries.C (v (.center j)) + L*MvPowerSeries.C (v (.log (row j) 0))
      MvPowerSeries.pderiv i (chosenTorusEnd x σ n g₂ z row col S y e j s) =
        chosenTorusEnd x σ n g₂ z row col S y e j s * (if s then D else -D))
    (i : Fin d) (j : PsiGenerator I J) :
    eval₂Hom (MvPowerSeries.C.comp σ) (chosenPhysicalGenerators x σ n g₂ z c row col S y e)
      (rawPsiField n g₂ t row col e i j) =
      MvPowerSeries.pderiv i (chosenPhysicalGenerators x σ n g₂ z c row col S y e j) := by
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · simp [rawPsiField,chosenPhysicalGenerators,rawPsiTangent,map_sum,Derivation.leibniz,
      MvPowerSeries.pderiv_X,MvPowerSeries.pderiv_C,Pi.single_apply,smul_eq_mul]
  · cases a with
    | inl a =>
      obtain ⟨hx,hy,hb⟩ := (jetAtPoint_spec (y a) (σ g₂/2)
        (fun j b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) (.log a b))).2
      simp only [map_natCast] at hx hy hb
      fin_cases r <;> simp [rawPsiField,chosenPhysicalGenerators,chosenPhysicalMoving,
        rawPsiTangent,chosenAxis,hx,hy,hb,map_ofNat]
    | inr a =>
      obtain ⟨hx,hy,hb⟩ := (jetAtPoint_spec ![σ (x (.inr (.inl (.inr a,1)))),
        σ (x (.inr (.inl (.inr a,2)))),σ (x (.inr (.inl (.inr a,0))))] (σ g₂/2)
        (fun j b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
          (chosenAxis (.inr a) b))).2
      simp only [map_natCast] at hx hy hb
      fin_cases r <;> simp [rawPsiField,chosenPhysicalGenerators,rawPsiTangent,hx,hy,hb,map_ofNat]
  · rw [show chosenPhysicalGenerators x σ n g₂ z c row col S y e (.inl (.inr (.inr (j,s)))) =
        chosenTorusEnd x σ n g₂ z row col S y e j s from rfl,ht]
    cases s <;> simp [rawPsiField,chosenPhysicalGenerators,rawPsiTangent,map_ofNat]
  · obtain ⟨h0,hx,_,_⟩ := jetAtPoint_spec (y (row j)) (σ g₂/2)
      (fun r b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e r) 1) (.log (row j) b))
    have hn : constantCoeff (chosenPhysicalMoving σ n g₂ y e (row j) 1 -
        MvPowerSeries.C (σ (c (col j)))⁻¹) ≠ 0 := by
      rw [map_sub,MvPowerSeries.constantCoeff_C]
      exact sub_ne_zero.mpr ((h0 0).trans_ne (hne j))
    simp only [map_natCast] at hx
    simp [rawPsiField,chosenPhysicalGenerators,rawPsiTangent,rawPsiInverse _ hn]
    simp [chosenPhysicalMoving,hx,mul_assoc,MvPowerSeries.pderiv_C]

#print axioms rawPsiField_eval
end
end Q484.Signed.Direct
