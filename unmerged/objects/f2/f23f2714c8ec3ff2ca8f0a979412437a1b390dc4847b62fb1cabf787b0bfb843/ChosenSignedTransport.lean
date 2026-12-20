import Q484.HeightFull.ChosenSignedMap
import Q484.HeightFull.ChosenSignedPaired
namespace Q484.JointCrystal
open Q484.Tensor MvPolynomial Q484.Signed.Direct
variable {F K E V U : Type} [Field F] [NormedField K] [NormedField E]

theorem signed_pair_transport (σ : F →+* K) (τ : K →+* E)
    (hτ : ∀ a, ‖τ a‖ = ‖a‖)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (idx : U → V) (x : V → K) (z : V → E) (hx : τ ∘ x = z)
    (raw : F) (P : MvPolynomial U F) (M A Q fee : ℝ)
    (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hraw : ‖σ raw‖ ≤ (2:ℝ)^M)
    (hfee : fee ≤ (2:ℝ)^(40*(A-Q)))
    (h : ‖τ (σ raw) - eval₂Hom (τ.comp σ) z (rename idx P)‖ ≤ (2:ℝ)^(-40*A)*fee) :
    localPair ((2:ℝ)^M) ((2:ℝ)^(-40*Q)) (σ raw) (eval (x ∘ idx) (MvPolynomial.map σ P)) := by
  let y := eval (x ∘ idx) (MvPolynomial.map σ P)
  have hy : τ y = eval₂Hom (τ.comp σ) z (rename idx P) := by
    rw [← hx, ← chosen_signed_map σ τ x (rename idx P)]
    simp only [map_rename, eval_rename, y]
  have hd : ‖σ raw - y‖ ≤ (2:ℝ)^(-40*Q) := by
    rw [← hτ, map_sub, hy]
    refine h.trans ((mul_le_mul_of_nonneg_left hfee (by positivity : 0 ≤ (2:ℝ)^(-40*A))).trans ?_)
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
    exact le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) (by ring))
  refine ⟨hraw,?_,hd⟩
  change ‖y‖ ≤ _
  have ht := ultra (σ raw) (-(σ raw - y))
  rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at ht
  exact ht.trans (max_le hraw (hd.trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))))
#print axioms signed_pair_transport
end Q484.JointCrystal
