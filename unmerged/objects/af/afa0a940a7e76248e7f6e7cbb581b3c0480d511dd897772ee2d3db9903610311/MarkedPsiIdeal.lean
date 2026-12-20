import Q484.HeightFull.MarkedPsiDen
namespace Q484.HeightGrid
open Q484.Crystal Q484.Readout Q484.PositiveSection Q484.Smooth MvPolynomial
open scoped NumberField Classical
variable {F A I J : Type} [Field F] [NumberField F] [Fintype A] {d : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (e : Fin d ≃ Col I J) (row col : J → I)
    (W : Col I J → A → MvPolynomial A F)
set_option maxHeartbeats 2000000

theorem markedPsiIdeal (q : MvPolynomial A F) (x : A → F) (k : Fin d → ℕ)
    (J₀ D E : ℕ) (Q B H : Ideal (𝓞 F))
    (hk : (∑ i,k i) ≤ J₀) (hd : q.totalDegree ≤ D) (he : ∀ i j, (W i j).totalDegree ≤ E)
    (hq : ∀ m, IdealClears Q (q.coeff m))
    (hw : ∀ i j m, IdealClears B ((W i j).coeff m))
    (hx : ∀ j, IdealClears H (x j)) :
    gridIdealClear (Q * H^D * (B * H^E)^J₀ * factorialIdeal J₀)
      (chosenMarkedJet e row col W q x k) := by
  apply markedPsiDen
  intro b
  let V := W ∘ e
  have hX : ∀ i j, zeroWordD V i (X j) = W (e i) j := by
    intro i j
    rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one]
    · rfl
    · intro a _ ha
      rw [pderiv_X_of_ne (Ne.symm ha), mul_zero]
    · simp
  have coeff (a : F) : eval x (algebraMap F (MvPolynomial A F) a) = a := eval_C a
  have start : IdealFlow (K := F) X (eval x) H q (H^D * Q) := by
    simpa only [aeval_X_left, AlgHom.id_apply] using
      idealFlow_aeval X (eval x) H Q q D hd (fun m _ => by rw [coeff]; exact hq m)
  have step : ∀ i j, IdealFlow (K := F) X (eval x) H (zeroWordD V i (X j))
      (H * (H^E * B)) := by
    intro i j
    exact idealFlow_generator_deriv X (eval x) H B (zeroWordD V i) j (W (e i) j)
      (by rw [aeval_X_left, AlgHom.id_apply, hX]) E ((he _ _).trans (Nat.le_succ E))
      (fun m _ => by rw [coeff]; exact hw _ _ m)
  have hv := (start.word (zeroWordD V) step b).eval (fun i => by rw [eval_X]; exact hx i)
  have same : (fun i (p : MvPolynomial A F) => zeroWordD V i p) =
      (fun i p => ∑ j, W (e i) j * pderiv j p) := by
    funext i p
    rw [zeroWordD_apply]
    rfl
  have hf (n : ℕ) : IdealClears (factorialIdeal (F:=F) n) (n.factorial : F)⁻¹ := by
    apply idealClears_natCast
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    exact (integralClosure ℤ F).toSubring.one_mem
  rw [mul_comm _ (eval x _), ← same]
  rw [mul_comm (H^D) Q, mul_comm (H^E) B] at hv
  exact (hv.mul (hf _)).restrict (Ideal.mul_mono (Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right hk))
    (factorialIdeal_anti hk))
#print axioms markedPsiIdeal
end Q484.HeightGrid

