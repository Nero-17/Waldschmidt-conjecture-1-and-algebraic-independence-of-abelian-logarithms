import Q484.HeightFull.ChosenHDerivative
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPowerSeries
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    [DecidableEq (Col I J)] (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ) (g₂ : F)
    (z : MarkParam I J → K) (row col : J → I) (y : I → Fin 3 → K) (e : Fin d ≃ Col I J)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1200000

theorem chosenHLogDerivative (b : J) (j : Fin d) (B : MvPowerSeries (Fin d) K) :
    let w := chosenPhysicalMoving σ n g₂ y e (row b)
    let E := MvPolynomial.eval₂Hom (C.comp σ) w
    let q := z (.inl (.inl (col b,0)))
    let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
    (∀ k, Summable (fun m : ℕ => coeff k (C q ^ (m+1) * E (psiHKernel g₂ m)))) →
    (∀ k, HasSum (fun m : ℕ => coeff k (C q ^ (m+1) *
      -(C (((m+1).factorial:K)⁻¹) * E ((hjetField (psiHZ g₂) 0)^[m] (MvPolynomial.X 1)))))
      (coeff k B)) →
    pderiv j (chosenPhysicalCenterLog x σ n z row col e b + chosenPhysicalH σ g₂ z w (col b)) =
      C (v (.center b)) + (B - C (z (.inr (col b)))) * C (v (.log (row b) 0)) := by
  intro w E q v hs hB
  have h : pderiv j (chosenPhysicalH σ g₂ z w (col b)) + C (q * v (.log (row b) 1)) =
      B * C (v (.log (row b) 0)) := by
    apply MvPowerSeries.ext
    intro k
    have hd := chosenPhysicalHDeriv σ g₂ z w (col b) j _ _
      (chosenMovingDeriv σ g₂ n y e (row b) j) hs k
    apply hd.unique
    simp only [chosenHKernelZ,map_neg,map_mul,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,
      map_inv₀,map_natCast,coeff_mul_C]
    simpa only [E,w,q,v,chosenHKernelZ,map_neg,map_mul,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,map_inv₀,map_natCast,coeff_mul_C] using (hB k).mul_right (v (.log (row b) 0))
  have hc : pderiv j (chosenPhysicalCenterLog x σ n z row col e b) =
      C (chosenPhysicalCenter σ n z row col e b j) := by
    simp [chosenPhysicalCenterLog,pderiv_X,pderiv_C,Derivation.leibniz,smul_eq_mul,Pi.single_apply]
  rw [map_add,hc,eq_sub_iff_add_eq.mpr h]
  change C (v (.center b) - z (.inr (col b)) * v (.log (row b) 0) + q * v (.log (row b) 1)) + _ = _
  simp only [map_add,map_sub,map_mul]
  ring
#print axioms chosenHLogDerivative
end
end Q484.Signed.Direct


