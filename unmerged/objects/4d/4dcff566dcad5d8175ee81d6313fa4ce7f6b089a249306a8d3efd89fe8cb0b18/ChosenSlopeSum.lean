import Q484.HeightFull.ChosenSlopeRename
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.CrystalFull Q484.HeightDisk MvPolynomial
noncomputable section
variable {F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [CompleteSpace K] [IsUltrametricDist K]
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

theorem chosenSlopeSum (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) (g₂ : F) (w w' : Fin 3 → MvPowerSeries (Fin d) K)
    (u : Fin d → Fin 2 → K) (q : K)
    (hf : jetInvariantAt ![w 1,w 2,w 0] (σ g₂ / 2) u)
    (he : jetInvariantAt ![w' 1,w' 2,w' 0] (σ g₂ / 2) u)
    (x y b : ℕ → K) (jet : HJet x y b (σ g₂))
    (hx : ‖x 0‖ ≤ (p:ℝ)^3) (hy : ‖y 0‖ ≤ ((p:ℝ)^3)^2)
    (hb : ‖b 0‖ ≤ (p:ℝ)^3) (hg : ‖σ g₂ / 2‖ ≤ ((p:ℝ)^3)^3)
    (hq : ‖q‖ ≤ ((p:ℝ)^6)⁻¹)
    (hstart : ∀ r, MvPowerSeries.constantCoeff (w r) = ![b 0,x 0,y 0] r)
    (hend : ∀ r, MvPowerSeries.constantCoeff (w' r) =
      ![jetShiftB b q 0 0,jetShift x q 0,jetShift y q 0] r) :
    ∀ k, HasSum (fun m : ℕ => MvPowerSeries.coeff k (MvPowerSeries.C q^(m+1) *
      -(MvPowerSeries.C (((m+1).factorial : K)⁻¹) *
      eval₂Hom (MvPowerSeries.C.comp σ) w ((hjetField (psiHZ g₂) 0)^[m] (X 1)))))
      (MvPowerSeries.coeff k (w 0 - w' 0)) := by
  have hc (a : Fin 3 → MvPowerSeries (Fin d) K) (t : F) :
      slopeEval σ a (C t) = MvPowerSeries.C (σ t) := by simp [slopeEval]
  have ea (a : Fin 3 → MvPowerSeries (Fin d) K) :
      chosenShiftXYZ (slopeEval σ a) () = ![a 1,a 2,a 0] := by
    unfold chosenShiftXYZ
    simp [slopeEval,directPsiAxis]
  have h := chosenShiftHJet (slopeEval σ w) σ g₂ () (hc w)
  have h' := chosenShiftHJet (slopeEval σ w') σ g₂ () (hc w')
  have e := h.uniq jet (by simpa [chosenShiftJet,directPsiDeriv,slopeEval,directPsiAxis] using hstart 1)
    (by simpa [chosenShiftJet,directPsiDeriv,slopeEval,directPsiAxis] using hstart 2)
    (by simpa [chosenShiftJet,directPsiDeriv,slopeEval,directPsiAxis] using hstart 0)
  have ex : chosenShiftJet (slopeEval σ w) g₂ () 1 = x := funext fun l => (e l).1
  have ey : chosenShiftJet (slopeEval σ w) g₂ () 2 = y := funext fun l => (e l).2.1
  have eb : chosenShiftJet (slopeEval σ w) g₂ () 0 = b := funext fun l => (e l).2.2
  have ha := chosenShiftInitial p (chosenShiftJet (slopeEval σ w) g₂ ())
    (chosenShiftJet (slopeEval σ w') g₂ ()) (σ g₂) q 0 h h'
    (by rw [ex]; exact hx) (by rw [ey]; exact hy) (by rw [eb]; exact hb) hg hq
    (by simp; positivity)
    (by rw [ex]; simpa [chosenShiftJet,directPsiDeriv,slopeEval,directPsiAxis] using hend 1)
    (by rw [ey]; simpa [chosenShiftJet,directPsiDeriv,slopeEval,directPsiAxis] using hend 2)
    (by rw [eb]; simpa [chosenShiftJet,directPsiDeriv,slopeEval,directPsiAxis] using hend 0) 0
  let f := fun l => slopeEval σ w (directPsiDeriv g₂ () 0 l)
  let g := fun l => slopeEval σ w' (directPsiDeriv g₂ () 0 l)
  let U : MvPowerSeries (Fin d) K := ∑ j, MvPowerSeries.C (u j 1) * MvPowerSeries.X j
  have du (j : Fin d) : MvPowerSeries.pderiv j U = MvPowerSeries.C (u j 1) := by
    simp [U,MvPowerSeries.pderiv_X,MvPowerSeries.pderiv_C,Derivation.leibniz,
      smul_eq_mul,Pi.single_apply]
  intro k
  have hl := chosenShiftLinear f g (MvPowerSeries.C q) U 0 (fun j => u j 0) 0
    (fun n => by simpa [chosenShiftJet,f,g] using ha n)
    (fun n j => by
      unfold f
      rw [chosenShiftFrame _ σ g₂ () u (hc w) (by rw [ea]; exact hf),du]; simp)
    (fun n j => by
      unfold g
      rw [chosenShiftFrame _ σ g₂ () u (hc w') (by rw [ea]; exact he),add_zero U,du]; simp)
    (by simp [MvPowerSeries.pderiv_C]) (by simp [U]) k
  have ht := ((hasSum_nat_add_iff' 1).mpr hl).neg
  convert ht using 1
  · funext m
    simp only [chosenShiftTerm,zero_add,f,slopeEval_iter,ite_self,add_zero,mul_neg,map_neg]
    rw [mul_comm (MvPowerSeries.C q ^ _)]
  · simp [chosenShiftTerm,f,g,directPsiDeriv,slopeEval,directPsiAxis]
#print axioms chosenSlopeSum
end
end Q484.Signed.Direct
