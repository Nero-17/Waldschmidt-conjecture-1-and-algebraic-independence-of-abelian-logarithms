import Q484.HeightFull.JetDenValue
import Q484.HeightFull.ChosenIdealWord

namespace Q484.HeightGrid
open Q484.Readout Q484.Smooth Q484.Mixed Q484.PositiveSection MvPolynomial
open scoped NumberField Classical
set_option maxHeartbeats 1600000
variable {F A V : Type} [Field F] [NumberField F] [Fintype A] {d : ℕ}

theorem manyPairWordClear (W : Fin d → A → MvPolynomial A F) (q : MvPolynomial A F)
    (x : A → F) (J D e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : q.totalDegree ≤ D) (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ m, IdealClears I (q.coeff m))
    (hw : ∀ i j m, IdealClears B ((W i j).coeff m))
    (hx : ∀ j, IdealClears H (x j)) {l : ℕ} (hl : l ≤ J) (a : Fin l → Fin d) :
    IdealClears (I * H^D * (B * H^e)^J * factorialIdeal J)
      (((l.factorial : F)⁻¹) * eval x (wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a q)) := by
  have hX : ∀ i j, zeroWordD W i (X j) = W i j := by
    intro i j
    rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one]
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
    · simp
  have coeff (c : F) : eval x (algebraMap F (MvPolynomial A F) c) = c := eval_C c
  have start : IdealFlow (K := F) X (eval x) H q (H^D * I) := by
    simpa only [aeval_X_left, AlgHom.id_apply] using
      idealFlow_aeval X (eval x) H I q D hd (fun m _ => by rw [coeff]; exact hq m)
  have step : ∀ i j, IdealFlow (K := F) X (eval x) H (zeroWordD W i (X j))
      (H * (H^e * B)) := by
    intro i j
    exact idealFlow_generator_deriv X (eval x) H B (zeroWordD W i) j (W i j)
      (by rw [aeval_X_left, AlgHom.id_apply, hX]) e ((he i j).trans (Nat.le_succ e))
      (fun m _ => by rw [coeff]; exact hw i j m)
  have h := (start.word (zeroWordD W) step a).eval (fun i => by rw [eval_X]; exact hx i)
  have hf : IdealClears (factorialIdeal (F := F) l) (l.factorial : F)⁻¹ := by
    apply idealClears_natCast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]
    exact (integralClosure ℤ F).toSubring.one_mem
  have same : (fun i (p : MvPolynomial A F) => zeroWordD W i p) =
      (fun i p => ∑ j, W i j * pderiv j p) := by
    funext i p
    rw [zeroWordD_apply]
  rw [← same, mul_comm ((l.factorial : F)⁻¹)]
  rw [mul_comm (H^D) I, mul_comm (H^e) B] at h
  exact (h.mul hf).restrict (Ideal.mul_mono (Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right hl))
    (factorialIdeal_anti hl))

theorem manyPairGridProd {E : Ideal (𝓞 F)} {l : ℕ} (f : Fin l → MvPolynomial V F)
    (hf : ∀ i, gridIdealClear E (f i)) :
    gridIdealClear (E^l) (∏ i, f i) := by
  induction l with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact gridIdealClear.one _
  | succ l ih =>
    rw [Fin.prod_univ_succ, pow_succ']
    exact (hf 0).mul (ih (fun i => f i.succ) (fun i => hf _))

#print axioms manyPairWordClear
#print axioms manyPairGridProd
end Q484.HeightGrid

