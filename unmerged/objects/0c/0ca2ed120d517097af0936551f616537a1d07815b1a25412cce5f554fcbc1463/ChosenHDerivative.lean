import Q484.HeightFull.ChosenEndpointCenter
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.CrystalFull MvPolynomial
noncomputable section
variable {I J F K : Type} [Field F] [CharZero F] [NormedField K] [CharZero K] {d : ℕ}
    (σ : F →+* K) (g₂ : F)
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 900000
theorem chosenHDerivEval (w : Fin 3 → MvPowerSeries (Fin d) K) (j : Fin d)
    (a b : K) (hw : ∀ s, MvPowerSeries.pderiv j (w s) =
      MvPolynomial.eval₂Hom (MvPowerSeries.C.comp σ) w (psiHZ g₂ 0 s) * MvPowerSeries.C a +
        (if s = 0 then MvPowerSeries.C b else 0))
    (P : MvPolynomial (Fin 3) F) :
    let E := eval₂Hom (MvPowerSeries.C.comp σ) w
    MvPowerSeries.pderiv j (E P) =
      E (hjetField (psiHZ g₂) 0 P) * MvPowerSeries.C a +
      E (pderiv 0 P) * MvPowerSeries.C b := by
  intro E
  induction P using MvPolynomial.induction_on with
  | C x => simp [E,hjetField_apply,MvPowerSeries.pderiv_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add,map_add,map_add,map_add]; ring
  | mul_X p s hp =>
    rw [map_mul,Derivation.leibniz,hp,Derivation.leibniz,Derivation.leibniz,hjetField_X]
    have he : E (X s) = w s := eval₂Hom_X' _ _ _
    rw [he,hw]
    by_cases h : s = 0 <;> simp [E,h,pderiv_X,smul_eq_mul,Ne.symm] <;> ring
theorem chosenHDerivFree (k : ℕ) :
    pderiv 0 ((hjetField (psiHZ g₂) 0)^[k] (X 1)) = 0 := by
  induction k with
  | zero => simp [pderiv_X]
  | succ k ih =>
    rw [Function.iterate_succ_apply',hjetField_apply,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h : pderiv 0 (psiHZ g₂ 0 i) = 0 := by
      fin_cases i <;> simp [psiHZ,pderiv_X,Derivation.leibniz]
      simpa using (pderiv (0 : Fin 3) : Derivation F _ _).map_natCast 6
    rw [Derivation.leibniz,h,pderiv_comm 0 i,ih]
    simp
theorem chosenHDerivKernel (m : ℕ) :
    pderiv 0 (psiHKernel g₂ m) = if m = 0 then -1 else 0 := by
  cases m with
  | zero => simp [psiHKernel]
  | succ m => simp [psiHKernel,Derivation.leibniz,chosenHDerivFree]

open MvPowerSeries in
theorem chosenPhysicalHDeriv (z : MarkParam I J → K) (w : Fin 3 → MvPowerSeries (Fin d) K)
    (i : I) (j : Fin d) (a b : K)
    (hw : ∀ s, MvPowerSeries.pderiv j (w s) =
      eval₂Hom (MvPowerSeries.C.comp σ) w (psiHZ g₂ 0 s) * MvPowerSeries.C a +
        (if s = 0 then MvPowerSeries.C b else 0))
    (hs : ∀ k, Summable (fun m : ℕ => coeff k (MvPowerSeries.C (z (.inl (.inl (i,0)))) ^ (m+1) *
      eval₂Hom (MvPowerSeries.C.comp σ) w (psiHKernel g₂ m)))) (k : Fin d →₀ ℕ) :
    let q := z (.inl (.inl (i,0)))
    let E := eval₂Hom (MvPowerSeries.C.comp σ) w
    HasSum (fun m : ℕ => coeff k (MvPowerSeries.C q ^ (m+1) *
      E (hjetField (psiHZ g₂) 0 (psiHKernel g₂ m)) * MvPowerSeries.C a))
      (coeff k (MvPowerSeries.pderiv j (chosenPhysicalH σ g₂ z w i) + MvPowerSeries.C (q*b))) := by
  intro q E
  let f := fun m : ℕ => MvPowerSeries.C q ^ (m+1) * E (psiHKernel g₂ m)
  have hd : HasSum (fun m : ℕ => coeff k (MvPowerSeries.pderiv j (f m)))
      (coeff k (MvPowerSeries.pderiv j (chosenPhysicalH σ g₂ z w i))) := by
    simp only [MvPowerSeries.coeff_pderiv]
    exact (hs (k + Finsupp.single j 1)).hasSum.mul_right _
  have h := hd.add (hasSum_ite_eq (0 : ℕ) (coeff k (MvPowerSeries.C (q*b))))
  rw [map_add]
  convert h using 1
  funext m
  have he := chosenHDerivEval σ g₂ w j a b hw (psiHKernel g₂ m)
  change MvPowerSeries.pderiv j (E _) = E _ * _ + E _ * _ at he
  rw [chosenHDerivKernel] at he
  unfold f
  rw [Derivation.leibniz,he,← map_pow MvPowerSeries.C,MvPowerSeries.pderiv_C]
  by_cases hm : m = 0
  · subst m
    simp only [↓reduceIte,pow_one,map_neg,map_one,smul_eq_mul,mul_zero,add_zero,map_mul]
    rw [← map_add]
    congr 1
    ring
  · simp [hm,Ne.symm hm,smul_eq_mul,mul_assoc]
theorem chosenHKernelZ (m : ℕ) :
    hjetField (psiHZ g₂) 0 (psiHKernel g₂ m) =
    -(C (((m+1).factorial : F)⁻¹) * (hjetField (psiHZ g₂) 0)^[m] (X 1)) := by
  cases m with
  | zero => simp [psiHKernel,hjetField_X,psiHZ]
  | succ m =>
    rw [psiHKernel,map_neg,Derivation.leibniz,Function.iterate_succ_apply']
    simp [smul_eq_mul,hjetField_apply]

theorem chosenMovingDeriv [DecidableEq (Col I J)] (n : ℕ) (y : I → Fin 3 → K)
    (e : Fin d ≃ Col I J) (i : I) (j : Fin d) :
    let w := chosenPhysicalMoving σ n g₂ y e i
    let v := chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1)
    ∀ s, MvPowerSeries.pderiv j (w s) =
      eval₂Hom (MvPowerSeries.C.comp σ) w (psiHZ g₂ 0 s) * MvPowerSeries.C (v (.log i 0)) +
        (if s = 0 then MvPowerSeries.C (v (.log i 1)) else 0) := by
  intro w v s
  have h := (jetAtPoint_spec (y i) (σ g₂ / 2)
    (fun j a => chosenPhysicalTangent (σ (n:F)) (Pi.single (e j) 1) (.log i a))).2
  fin_cases s
  · simpa [w,chosenPhysicalMoving,v,psiHZ] using h.2.2 j
  · simpa [w,chosenPhysicalMoving,v,psiHZ] using h.1 j
  · change _ = eval₂Hom (MvPowerSeries.C.comp σ) w (6 * (X 1 * X 1) - C (g₂/2)) * _ + _
    rw [map_sub,map_mul,map_ofNat,map_mul,eval₂Hom_X',eval₂Hom_C,RingHom.comp_apply,map_div₀,map_ofNat]
    simpa [w,chosenPhysicalMoving,v,pow_two] using h.2.1 j
#print axioms chosenPhysicalHDeriv
#print axioms chosenMovingDeriv
end
end Q484.Signed.Direct



