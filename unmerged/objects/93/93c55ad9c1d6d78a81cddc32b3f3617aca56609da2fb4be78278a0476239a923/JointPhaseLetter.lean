import Q484.CrystalFull.JointPhaseCircle
import Q484.Local.DiscLetterGauss
import Q484.Readout.CircleJet

namespace Q484.CrystalFull
open Q484.Readout Q484.Local Q484.FourierCut Q484.Smooth

variable {F I G : Type} [Field F] {d : ℕ}
    (q : MvPolynomial I F) (B : G → I → (Fin d → ℕ) → F)

theorem joint_letter_circle (τ : F →+* ℂ) (y : G) (r : ℝ)
    (z : (Fin d → ℂ) → I → ℂ)
    (hs : ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → ∀ u,
      HasSum (fun k => τ (B y u k) * ∏ j, ((r : ℂ) * w j) ^ k j) (z w u))
    (w : Fin d → ℂ) (hw : ∀ i, ‖w i‖ = 1) :
    HasSum (fun k => τ (letterCoeff q (B y) k) * (r : ℂ) ^ (∑ i, k i) *
      ∏ j, w j ^ k j) (MvPolynomial.eval (z w) (MvPolynomial.map τ q)) := by
  simpa only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc]
    using letterCoeff_sum τ q (B y) (fun j => (r : ℂ) * w j) (z w) (hs w hw)

theorem joint_letter_main (τ : F →+* ℂ) (ψ : G → ℂ) (v : Fin d → ℂ)
    (y : G) (z : (Fin d → ℂ) → I → ℂ) {J : ℕ} {r ε : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (he : 0 ≤ ε)
    (hs : ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → ∀ u,
      HasSum (fun k => τ (B y u k) * ∏ j, ((r : ℂ) * w j) ^ k j) (z w u))
    (hf : ∀ w : Fin d → ℂ, (∀ j, ‖w j‖ = 1) →
      ‖MvPolynomial.eval (z w) (MvPolynomial.map τ q) -
        ψ y * Complex.exp (∑ j, v j * ((r : ℂ) * w j))‖ ≤ ε * r ^ J) :
    ∀ k : Fin d → ℕ, (∑ j, k j) < J →
      ‖τ (letterCoeff q (B y) k) - stationJetCoeff ψ (fun _ => v) y k‖ ≤ ε :=
  joint_shift_circle τ (fun x => letterCoeff q (B x)) ψ v y
    (fun w => MvPolynomial.eval (z w) (MvPolynomial.map τ q)) hr hr' he
    (joint_letter_circle q B τ y r z hs) hf

theorem joint_letter_conjugate (τ : F →+* ℂ) (y : G)
    (g : (Fin d → ℂ) → I → ℂ) (v : Fin d → Fin d → ℂ)
    {S : Set (Fin d → ℝ)} {η ρ W r R : ℝ} (hg : generatorBalls g S η ρ W)
    (x : Fin d → ℝ) (hx : η < Metric.infDist x Sᶜ) (hW : 1 ≤ W)
    (hr : 0 < r) (hrR : r < R)
    (hv : ∀ z : Fin d → ℂ, ‖z‖ < R → ‖∑ j, z j • v j‖ ≤ ρ)
    (hs : ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) → ∀ u,
      HasSum (fun k => τ (B y u k) * ∏ j, ((r : ℂ) * w j) ^ k j)
        (g ((fun i => (x i : ℂ)) + ∑ j, ((r : ℂ) * w j) • v j) u))
    (k : Fin d → ℕ) :
    τ (letterCoeff q (B y) k) =
      holoMultiDeriv v k (conjugatePolynomial τ q g) (fun i => (x i : ℂ)) /
        (∏ j, ((k j).factorial : ℂ)) :=
  (generator_circle τ q g v hg x hx hW hr hrR hv
    (fun m => τ (letterCoeff q (B y) m))
    (joint_letter_circle q B τ y r
      (fun w => g ((fun i => (x i : ℂ)) + ∑ j, ((r : ℂ) * w j) • v j)) hs) k).symm

theorem joint_letter_receive {L : Type} [NormedField L] (σ : F →+* L)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖) (y : G)
    {δ H M : ℝ} (hd : 0 ≤ δ) (hH : 1 ≤ H)
    (hB : ∀ u k, ‖σ (B y u k)‖ * δ^(∑ i, k i) ≤ H)
    (hq : ∀ m, ‖σ (q.coeff m)‖ ≤ M) (k : Fin d → ℕ) :
    ‖σ (letterCoeff q (B y) k)‖ * δ^(∑ i, k i) ≤ M * H^q.totalDegree :=
  discLetterGauss σ ultra q (B y) hd hH hB hq k

end Q484.CrystalFull
