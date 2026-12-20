import Q484.HeightFull.ChosenShiftFrame
import Q484.HeightFull.ChosenShiftInitial
import Q484.HeightFull.ChosenShiftLinear
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull Q484.HeightDisk MvPolynomial
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
noncomputable section
theorem chosenShiftTotal (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (φ : MvPolynomial (MarkParam I J) (MvPolynomial (ChosenGenerator I J) F) →+*
      MvPowerSeries (Fin d) K)
    (ψ : MvPolynomial (ChosenGenerator I J) F →+* MvPowerSeries (Fin d) K)
    (ι : F →+* K) (n : ℕ) (g₂ : F) (i : I) (u v : Fin d → Fin 2 → K)
    (hc : ∀ a, φ (C (C a)) = MvPowerSeries.C (ι a))
    (hc' : ∀ a, ψ (C a) = MvPowerSeries.C (ι a))
    (hf : jetInvariantAt (chosenShiftXYZ (φ.comp C) i) (ι g₂ / 2) u)
    (hf' : jetInvariantAt (chosenShiftXYZ ψ i) (ι g₂ / 2) (u+v))
    (ht : ∀ a j, MvPowerSeries.pderiv j (chosenShiftArg φ n i a) = MvPowerSeries.C (v j a))
    (x y b : ℕ → K) (jet : HJet x y b (ι g₂))
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖ι g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hz : ∀ a, ‖MvPowerSeries.constantCoeff (chosenShiftArg φ n i a)‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ r, MvPowerSeries.constantCoeff (chosenShiftXYZ (φ.comp C) i r) = ![x 0,y 0,b 0] r)
    (hend : ∀ r, MvPowerSeries.constantCoeff (chosenShiftXYZ ψ i r) =
      let z := fun a => MvPowerSeries.constantCoeff (chosenShiftArg φ n i a)
      ![jetShift x (z 0) 0,jetShift y (z 0) 0,jetShiftB b (z 0) (z 1) 0] r)
    (r : Fin 3) :
    chosenTotalSums (PowerSeries.map φ (directPsiShift n g₂ i r)) (ψ (X (directPsiAxis i r))) := by
  let f := fun l => (φ.comp C) (directPsiDeriv g₂ i r l)
  let g := fun l => ψ (directPsiDeriv g₂ i r l)
  let T := chosenShiftArg φ n i
  let U := if r = 0 then ∑ j, MvPowerSeries.C (u j 1) * MvPowerSeries.X j else 0
  let V := if r = 0 then T 1 else 0
  have hu : MvPowerSeries.constantCoeff U = 0 := by
    unfold U; split <;> simp
  have du (j : Fin d) : MvPowerSeries.pderiv j U =
      if r = 0 then MvPowerSeries.C (u j 1) else 0 := by
    unfold U
    split <;> simp [MvPowerSeries.pderiv_X,MvPowerSeries.pderiv_C,Derivation.leibniz,
      smul_eq_mul,Pi.single_apply]
  have dv (j : Fin d) : MvPowerSeries.pderiv j V =
      if r = 0 then MvPowerSeries.C (v j 1) else 0 := by
    unfold V T; split <;> simp [ht]
  have hs := chosenShiftHJet (φ.comp C) ι g₂ i hc
  have he := chosenShiftHJet ψ ι g₂ i hc'
  have ea := hs.uniq jet (hstart 0) (hstart 1) (hstart 2)
  have ex : chosenShiftJet (φ.comp C) g₂ i 1 = x := funext fun l => (ea l).1
  have ey : chosenShiftJet (φ.comp C) g₂ i 2 = y := funext fun l => (ea l).2.1
  have eb : chosenShiftJet (φ.comp C) g₂ i 0 = b := funext fun l => (ea l).2.2
  have ha := chosenShiftInitial p (chosenShiftJet (φ.comp C) g₂ i) (chosenShiftJet ψ g₂ i)
    (ι g₂) (MvPowerSeries.constantCoeff (T 0)) (MvPowerSeries.constantCoeff (T 1))
    hs he (by rw [ex]; exact hx) (by rw [ey]; exact hy) (by rw [eb]; exact hb) hg
    (hz 0) (hz 1) (by rw [ex]; exact hend 0) (by rw [ey]; exact hend 1)
    (by rw [eb]; exact hend 2) r
  have hl : ∀ m, HasSum (fun l => MvPowerSeries.coeff m
      (chosenShiftTerm f (T 0) 0 l + if l = 1 then V else 0))
      (MvPowerSeries.coeff m (g 0)) := by
    refine chosenShiftLinear f g (T 0) U V (fun j => u j 0) (fun j => v j 0) ?_ ?_ ?_ (ht 0) hu
    · intro l
      unfold V
      rw [apply_ite MvPowerSeries.constantCoeff,map_zero]
      exact ha l
    · intro l j
      unfold f
      rw [chosenShiftFrame (φ.comp C) ι g₂ i u hc hf,du]
      by_cases h : l = 0 <;> simp [h]
    · intro l j
      unfold g
      rw [chosenShiftFrame ψ ι g₂ i (u+v) hc' hf',map_add (MvPowerSeries.pderiv j) U V,du,dv]
      by_cases h : l = 0 <;> by_cases hr : r = 0 <;> simp [h,hr]
  have hfct (l : ℕ) : φ (C (C ((l.factorial : F)⁻¹))) = MvPowerSeries.C ((l.factorial : K)⁻¹) := by
    rw [hc,map_inv₀,map_natCast]
  intro m
  refine (hl m).congr_fun ?_
  intro l
  rw [PowerSeries.coeff_map,directPsiShift,PowerSeries.coeff_mk]
  congr 1
  simp only [chosenShiftTerm,f,RingHom.comp_apply,zero_add,T,chosenShiftArg,V,
    map_add,map_mul,map_pow,hfct,apply_ite φ,map_zero]
  by_cases h : l = 1 <;> simp [h] <;> ring
#print axioms chosenShiftTotal
end
end Q484.Signed.Direct

