import Q484.SignedFull.DirectPsiShift
import Q484.HeightFull.HJetMatch
import Q484.HeightDisk.TranslateJet
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk MvPolynomial
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
set_option maxHeartbeats 1000000
noncomputable section

def chosenShiftJet (φ : MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K)
    (g₂ : F) (i : I) (r : Fin 3) (n : ℕ) :=
  MvPowerSeries.constantCoeff (φ (directPsiDeriv g₂ i r n))

theorem chosenShiftHJet (φ : MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K)
    (ι : F →+* K) (g₂ : F) (i : I) (hc : ∀ a, φ (C a) = MvPowerSeries.C (ι a)) :
    HJet (chosenShiftJet φ g₂ i 1) (chosenShiftJet φ g₂ i 2) (chosenShiftJet φ g₂ i 0) (ι g₂) := by
  classical
  letI := ι.toAlgebra
  let ev : MvPolynomial (ChosenGenerator I J) F →ₐ[F] K :=
    { MvPowerSeries.constantCoeff.comp φ with
      commutes' := fun a => by
        change MvPowerSeries.constantCoeff (φ (C a)) = ι a
        rw [hc,MvPowerSeries.constantCoeff_C] }
  refine derivation_hjet (directPsiDz g₂ i) ev (X (directPsiAxis i 1))
    (X (directPsiAxis i 2)) (X (directPsiAxis i 0)) g₂ ?_ ?_ ?_
  all_goals simp [directPsiDz,directPsiAxis,pderiv_X,smul_eq_mul]

variable [CompleteSpace K] [IsUltrametricDist K]
theorem chosenShiftInitial (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (x y : Fin 3 → ℕ → K) (g u v : K)
    (h : HJet (x 1) (x 2) (x 0) g)
    (h' : HJet (y 1) (y 2) (y 0) g)
    (hx : ‖x 1 0‖ ≤ (p:ℝ)^3) (hy : ‖x 2 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖x 0 0‖ ≤ (p:ℝ)^3) (hg : ‖g / 2‖ ≤ ((p:ℝ)^3)^3)
    (hu : ‖u‖ ≤ ((p:ℝ)^6)⁻¹) (hv : ‖v‖ ≤ ((p:ℝ)^6)⁻¹)
    (ex : y 1 0 = jetShift (x 1) u 0) (ey : y 2 0 = jetShift (x 2) u 0)
    (eb : y 0 0 = jetShiftB (x 0) u v 0) (r : Fin 3) (n : ℕ) :
    HasSum (fun j : ℕ => x r (n+j) / (j.factorial : K) * u^j)
      (y r n - if n = 0 then (if r = 0 then v else 0) else 0) := by
  have h1 : 1 ≤ (p:ℝ) := by exact_mod_cast hp.out.one_le
  have a := h.bound (one_le_pow₀ h1) hx hy hb hg
  have e := h'.uniq (translateJet p h hx hy hb hg hu hv).1 ex ey eb n
  fin_cases r <;> norm_num
  · rw [e.2.2]
    simp only [jetShiftB,if_true,add_sub_cancel_right]
    exact (jetShift_estimate p (d:=1) (fun i => (a i).2.2) hu n).1.of_norm.hasSum
  · rw [e.1]
    simpa [jetShift] using (jetShift_estimate p (d:=1) (fun i => (a i).1) hu n).1.of_norm.hasSum
  · rw [e.2.1]
    simpa [jetShift] using (jetShift_estimate p (d:=2) (fun i => (a i).2.1) hu n).1.of_norm.hasSum
#print axioms chosenShiftHJet
#print axioms chosenShiftInitial
end
end Q484.Signed.Direct

