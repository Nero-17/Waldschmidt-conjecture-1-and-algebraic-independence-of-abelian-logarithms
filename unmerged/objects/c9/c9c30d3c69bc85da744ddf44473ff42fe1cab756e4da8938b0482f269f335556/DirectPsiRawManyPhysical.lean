import Q484.SignedFull.DirectPsiRawPhysical
import Q484.SignedFull.DirectPsiRawManyField

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull Matrix
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : PsiAxis I → F)
    (z : MarkParam I J → K) (c t : I → F)
    (row col : J → I) (S : I → PowerSeries F) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000




variable [CompleteSpace K] [IsUltrametricDist K]

open MvPowerSeries in
def chosenManyPhysicalGenerators : PsiGenerator I J → MvPowerSeries (Fin d) K
  | .inl (.inl _) => C (σ (x (.inl ()))) +
      ∑ j, C (chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) .scalar) * X j
  | .inl (.inr (.inl (.inl i,r))) => chosenPhysicalMoving σ n (g₂ (.inl i)) y e i r
  | .inl (.inr (.inl (.inr i,r))) =>
      jetAtPoint ![σ (x (.inr (.inl (.inr i,1)))),σ (x (.inr (.inl (.inr i,2)))),
        σ (x (.inr (.inl (.inr i,0))))] (σ (g₂ (.inr i))/2)
        (fun j a => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
          (chosenAxis (.inr i) a)) (![2,0,1] r)
  | .inl (.inr (.inr (b,s))) => chosenTorusEnd x σ n (g₂ (.inl (row b))) z row col (S (row b)) y e b s
  | .inr b => (chosenPhysicalMoving σ n (g₂ (.inl (row b))) y e (row b) 1 - C (σ (c (col b)))⁻¹)⁻¹

open MvPolynomial
open MvPowerSeries in
theorem rawPsiManyField_eval
    (hne : ∀ j, y (row j) 0 ≠ (σ (c (col j)))⁻¹)
    (ht : ∀ j s i,
      let w := chosenPhysicalMoving σ n (g₂ (.inl (row j))) y e (row j)
      let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e i) 1)
      let L := (w 2-MvPowerSeries.C (σ (t (col j)))) *
        (w 1-MvPowerSeries.C (σ (c (col j)))⁻¹)⁻¹ * MvPowerSeries.C (2:K)⁻¹
      let D := MvPowerSeries.C (v (.center j)) + L*MvPowerSeries.C (v (.log (row j) 0))
      MvPowerSeries.pderiv i (chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s) =
        chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s * (if s then D else -D))
    (i : Fin d) (j : PsiGenerator I J) :
    eval₂Hom (MvPowerSeries.C.comp σ) (chosenManyPhysicalGenerators x σ n g₂ z c row col S y e)
      (rawPsiManyField n g₂ t row col e i j) =
      MvPowerSeries.pderiv i (chosenManyPhysicalGenerators x σ n g₂ z c row col S y e j) := by
  rcases j with (_ | (⟨a,r⟩ | ⟨j,s⟩)) | j
  · simp [rawPsiManyField,rawPsiField,chosenManyPhysicalGenerators,rawPsiTangent,map_sum,Derivation.leibniz,
      MvPowerSeries.pderiv_X,MvPowerSeries.pderiv_C,Pi.single_apply,smul_eq_mul]
  · cases a with
    | inl a =>
      obtain ⟨hx,hy,hb⟩ := (jetAtPoint_spec (y a) (σ (g₂ (.inl a))/2)
        (fun j b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) (.log a b))).2
      simp only [map_natCast] at hx hy hb
      fin_cases r <;> simp [rawPsiManyField,rawPsiField,chosenManyPhysicalGenerators,chosenPhysicalMoving,
        rawPsiTangent,chosenAxis,hx,hy,hb,map_ofNat]
    | inr a =>
      obtain ⟨hx,hy,hb⟩ := (jetAtPoint_spec ![σ (x (.inr (.inl (.inr a,1)))),
        σ (x (.inr (.inl (.inr a,2)))),σ (x (.inr (.inl (.inr a,0))))] (σ (g₂ (.inr a))/2)
        (fun j b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
          (chosenAxis (.inr a) b))).2
      simp only [map_natCast] at hx hy hb
      fin_cases r <;> simp [rawPsiManyField,rawPsiField,chosenManyPhysicalGenerators,rawPsiTangent,hx,hy,hb,map_ofNat]
  · rw [show chosenManyPhysicalGenerators x σ n g₂ z c row col S y e (.inl (.inr (.inr (j,s)))) =
        chosenTorusEnd x σ n (g₂ (.inl (row j))) z row col (S (row j)) y e j s from rfl,ht]
    cases s <;> simp [rawPsiManyField,rawPsiField,chosenManyPhysicalGenerators,rawPsiTangent,map_ofNat]
  · obtain ⟨h0,hx,_,_⟩ := jetAtPoint_spec (y (row j)) (σ (g₂ (.inl (row j)))/2)
      (fun r b => chosenPhysicalTangent (σ (n:F)) (Pi.single (e r) 1) (.log (row j) b))
    have hn : constantCoeff (chosenPhysicalMoving σ n (g₂ (.inl (row j))) y e (row j) 1 -
        MvPowerSeries.C (σ (c (col j)))⁻¹) ≠ 0 := by
      rw [map_sub,MvPowerSeries.constantCoeff_C]
      exact sub_ne_zero.mpr ((h0 0).trans_ne (hne j))
    simp only [map_natCast] at hx
    simp [rawPsiManyField,rawPsiField,chosenManyPhysicalGenerators,rawPsiTangent,rawPsiInverse _ hn]
    simp [chosenPhysicalMoving,hx,mul_assoc,MvPowerSeries.pderiv_C]

#print axioms rawPsiManyField_eval
end
end Q484.Signed.Direct


