import Q484.MixedFull.JetPolynomialCost
import Q484.Readout.IdealPolynomial
import Q484.PositiveSection.ZeroDeriv

namespace Q484.HeightFull
open Q484.Readout Q484.Smooth Q484.Mixed Q484.PositiveSection MvPolynomial
open scoped NumberField Classical

set_option maxHeartbeats 1600000
variable {F ρ U : Type} [Field F] [NumberField F] [Fintype ρ] {n : ℕ}
    (W : Fin n → ρ → MvPolynomial ρ F) (q : U → MvPolynomial ρ F)
    (x : ρ → F) (J d e : ℕ) (I B H : Ideal (𝓞 F))
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : ∀ u m, IdealClears I ((q u).coeff m))
    (hw : ∀ i j m, IdealClears B ((W i j).coeff m))
    (hx : ∀ j, IdealClears H (x j))

include hd he hq hw hx

theorem mixedJetPoly_den (u : U) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    IdealClears (I * H^d * (B * H^e)^J * factorialIdeal J)
      (eval x (mixedJetPoly W q u k)) := by
  have hX : ∀ i j, zeroWordD W i (X j) = W i j := by
    intro i j
    rw [zeroWordD_apply, Finset.sum_eq_single j, pderiv_X_self, mul_one]
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb), mul_zero]
    · simp
  have coeff (a : F) : eval x (algebraMap F (MvPolynomial ρ F) a) = a :=
    eval_C a
  have start : IdealFlow (K := F) X (eval x) H (q u) (H^d * I) := by
    simpa only [aeval_X_left, AlgHom.id_apply] using
      idealFlow_aeval X (eval x) H I (q u) d (hd u)
        (fun m _ => by rw [coeff]; exact hq u m)
  have step : ∀ i j, IdealFlow (K := F) X (eval x) H (zeroWordD W i (X j))
      (H * (H^e * B)) := by
    intro i j
    exact idealFlow_generator_deriv X (eval x) H B (zeroWordD W i) j (W i j)
      (by rw [aeval_X_left, AlgHom.id_apply, hX]) e ((he i j).trans (Nat.le_succ e))
      (fun m _ => by rw [coeff]; exact hw i j m)
  have words : ∀ l : ℕ, l ≤ J → ∀ a : Fin l → Fin n,
      IdealClears (H^d * I * (H^e * B)^l)
        (eval x (wordDeriv (fun i => zeroWordD W i) a (q u))) := by
    intro l _ a
    exact (start.word (zeroWordD W) step a).eval (fun i => by rw [eval_X]; exact hx i)
  have h := algebraicJet_clears_direct (fun i => zeroWordD W i) (eval x) (q u) words k hk
  rw [pow_one, mul_comm (H^d) I, mul_comm (H^e) B] at h
  have same : (fun i (p : MvPolynomial ρ F) => zeroWordD W i p) =
      (fun i p => ∑ j, W i j * pderiv j p) := by
    funext i p
    rw [zeroWordD_apply]
  rw [mixedJetPoly, zeroWordSum_eval, ← same]
  exact h.restrict (Ideal.mul_mono (Ideal.mul_mono le_rfl (Ideal.pow_le_pow_right hk))
    (factorialIdeal_anti hk))

theorem mixedJetPoly_aeval_den (u : U) (k : Fin n → ℕ) (hk : (∑ i, k i) ≤ J) :
    IdealClears (I * H^d * (B * H^e)^J * factorialIdeal J)
      (aeval x (mixedJetPoly W q u k)) := by
  rw [aeval_eq_eval]
  exact mixedJetPoly_den W q x J d e I B H hd he hq hw hx u k hk

#print axioms mixedJetPoly_den
#print axioms mixedJetPoly_aeval_den
end Q484.HeightFull
