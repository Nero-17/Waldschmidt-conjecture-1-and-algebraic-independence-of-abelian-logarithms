import Q484.HeightFull.ChosenShiftFlow
import Q484.HeightFull.ChosenPowerChart
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull MvPolynomial
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 900000
noncomputable section

def chosenShiftXYZ (φ : MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K)
    (i : I) : Fin 3 → MvPowerSeries (Fin d) K :=
  ![φ (X (directPsiAxis i 1)),φ (X (directPsiAxis i 2)),φ (X (directPsiAxis i 0))]

theorem chosenShiftFrame (φ : MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K)
    (ι : F →+* K) (g₂ : F) (i : I) (u : Fin d → Fin 2 → K)
    (hc : ∀ a, φ (C a) = MvPowerSeries.C (ι a))
    (hf : jetInvariantAt (chosenShiftXYZ φ i) (ι g₂ / 2) u)
    (r : Fin 3) (n : ℕ) (j : Fin d) :
    MvPowerSeries.pderiv j (φ (directPsiDeriv g₂ i r n)) =
      MvPowerSeries.C (u j 0) * φ (directPsiDeriv g₂ i r (n+1)) +
      if n = 0 ∧ r = 0 then MvPowerSeries.C (u j 1) else 0 := by
  classical
  refine chosenShiftFlow g₂ i φ (fun a l => by rw [hc,MvPowerSeries.pderiv_C])
    (fun l => u l 0) (fun l => u l 1) ?_ r n j
  intro s l
  have a := hf.1 l
  have b := hf.2.1 l
  have c := hf.2.2 l
  simp [chosenShiftXYZ,directPsiAxis] at a b c
  fin_cases s <;> simp [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul,hc,map_ofNat,a,b,c] <;> ring

def chosenShiftArg (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
    MvPowerSeries (Fin d) K) (n : ℕ) (i : I) (a : Fin 2) :=
  φ (C (C (n:F) * X (.inl ())) * X (.inl (.inl (i,a))))

#print axioms chosenShiftFrame
end
end Q484.Signed.Direct
