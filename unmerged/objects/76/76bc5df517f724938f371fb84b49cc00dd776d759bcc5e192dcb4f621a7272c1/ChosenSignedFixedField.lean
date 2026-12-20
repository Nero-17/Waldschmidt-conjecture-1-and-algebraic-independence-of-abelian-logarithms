import Q484.PositiveSection.ZeroDeriv
import Q484.SignedFull.DirectFinalJetFixedAxis
import Q484.SignedFull.DirectJetPower
import Q484.Readout.FlowLift

namespace Q484.Signed.Direct
open Q484.Crystal Q484.CrystalFull Q484.Readout Q484.PositiveSection Q484.Mixed MvPolynomial
noncomputable section
variable {I J : Type} [DecidableEq (Col I J)] {n : ℕ}
    {F : Type} [Field F] (re : Fin n ≃ Col I J) (c : Fin 2 → F)

def finalJetFixedField (t : Fin n) (p : Fin 2 × Fin 3) : MvPolynomial (Fin 2 × Fin 3) F :=
  let v := finalJetFixedAxis F re p.1 t
  if p.2 = 0 then X (p.1,1) * C (v 0)
  else if p.2 = 1 then (C (6:F) * X (p.1,0)^2 - C (c p.1)) * C (v 0)
  else X (p.1,0) * C (v 0) + C (v 1)

theorem finalJetFixedField_degree (t : Fin n) (p : Fin 2 × Fin 3) :
    (finalJetFixedField re c t p).totalDegree ≤ 2 := by
  unfold finalJetFixedField
  split
  · exact (totalDegree_mul _ _).trans (by simp)
  split
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,add_zero]
    exact (totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans
      (by rw [totalDegree_C,zero_add,totalDegree_X_pow])) (by simp))
  exact (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans (by simp)) (by simp))

section
variable {K : Type} [NormedField K] [CharZero K] (z : Fin 2 × Fin 3 → K) (b : Fin 2 → K)

theorem finalJetFixedFamily_constant (p : Fin 2 × Fin 3) :
    MvPowerSeries.constantCoeff (finalJetFixedFamily re z b p) = z p :=
  (jetAtPoint_spec (fun a => z (p.1,a)) (b p.1) (finalJetFixedAxis K re p.1)).1 p.2

theorem finalJetFixedField_eval (t : Fin n) (p : Fin 2 × Fin 3) :
    aeval (finalJetFixedFamily re z b) (finalJetFixedField re b t p) =
      MvPowerSeries.pderiv t (finalJetFixedFamily re z b p) := by
  obtain ⟨j,a⟩ := p
  obtain ⟨hx,hy,hz⟩ := (jetAtPoint_spec (fun i => z (j,i)) (b j) (finalJetFixedAxis K re j)).2
  fin_cases a <;> simp [finalJetFixedField, finalJetFixedFamily, jetPointFamily, hx, hy, hz,
    MvPowerSeries.algebraMap_apply] <;> simp only [map_ofNat, true_or, or_true]

theorem finalJetFixedFamily_deriv (t : Fin n) (f : MvPolynomial (Fin 2 × Fin 3) K) :
    MvPowerSeries.pderiv t (aeval (finalJetFixedFamily re z b) f) =
    aeval (finalJetFixedFamily re z b) (∑ p, finalJetFixedField re b t p * pderiv p f) :=
  flowLift_step _ _ _ (fun p => (finalJetFixedField_eval re z b t p).symm) f

theorem finalJetFixedFamily_coeff {U : Type} (f : U → MvPolynomial (Fin 2 × Fin 3) K)
    (u : U) (k : Fin n → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (finalJetFixedFamily re z b) (f u)) =
    eval z (zeroWordSum (fun _ a t => wordDeriv
      (fun i q => ∑ j, finalJetFixedField re b i j * pderiv j q) a (f t)) u k) := by
  rw [mixedJetPoly_power (finalJetFixedField re b) f _ (finalJetFixedField_eval re z b) u k]
  simp only [finalJetFixedFamily_constant, aeval_eq_eval, mixedJetPoly]

theorem finalJetFixedFamily_algebraicJet (f : MvPolynomial (Fin 2 × Fin 3) K) (k : Fin n → ℕ) :
    MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm k)
      (aeval (finalJetFixedFamily re z b) f) =
    algebraicJet (fun i => zeroWordD (finalJetFixedField re b) i) (aeval z) f k := by
  have h := finalJetFixedFamily_coeff re z b (fun _ : Unit => f) () k
  rw [zeroWordSum_eval] at h
  have he : (fun i => ⇑(zeroWordD (finalJetFixedField re b) i)) =
      (fun i q => ∑ j, finalJetFixedField re b i j * pderiv j q) := by
    funext i q
    exact zeroWordD_apply _ _ _
  unfold algebraicJet
  rw [he]
  simp only [aeval_eq_eval]
  exact h

#print axioms finalJetFixedFamily_algebraicJet
#print axioms finalJetFixedFamily_coeff
#print axioms finalJetFixedFamily_deriv
#print axioms finalJetFixedField_degree
end
end
end Q484.Signed.Direct


