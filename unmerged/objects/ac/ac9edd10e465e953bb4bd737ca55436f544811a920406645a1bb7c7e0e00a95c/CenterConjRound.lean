import Q484.JointCrystal.CenterConjTarget
namespace Q484.JointCrystal
open NumberField Q484.Local
open scoped Classical
noncomputable section
variable {K F : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    (τ : F →+* ℂ) (i : K) (hi : τ (algebraMap K F i) = Complex.I)
local notation "Γ" => F ≃ₐ[K] F
include hi in
theorem centerConjRound (fw : complexBallApproximation F)
    (a : (Γ) → ℂ) {A : ℝ} (ha : ∀ g, ‖a g‖ ≤ A)
    (bits : ℕ) {ε : ℝ} (he : Real.exp (ballThreshold F) ≤ 2^bits * ε) :
    ∃ y : F, (∀ v : FinitePlace F, v ((2:F)^bits * y) ≤ 1) ∧
      (∀ w : InfinitePlace F, ‖w.embedding y‖ ≤ A + ε) ∧
      ∀ g : Γ, ‖centerConjMap τ g y - a g‖ ≤ ε := by
  obtain ⟨c,hc,hb,hg⟩ := centerConjTarget τ i hi a ha
  obtain ⟨x,hx,_,hw⟩ := fw ∅ (fun _ => 0) (fun _ => 1)
    (fun w => (2:ℂ)^bits * c w) (fun _ => Real.exp (ballThreshold F)) (by simp)
    (fun w h => by rw [show (2:ℂ)^bits = (((2:ℝ)^bits : ℝ) : ℂ) by simp]; rw [Complex.mul_im,Complex.ofReal_im,hc w h]; ring) (fun _ => Real.exp_pos _) (by
      simp only [Real.log_exp,← Finset.sum_mul,infinite_weight_normalized,one_mul,Finset.sum_empty,add_zero,le_refl])
  let y := x / (2:F)^bits
  have ey : (2:F)^bits * y = x := mul_div_cancel₀ _ (pow_ne_zero _ (by norm_num : (2:F) ≠ 0))
  have h (w : InfinitePlace F) : ‖w.embedding y - c w‖ ≤ ε := by
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^bits)
    rw [← show ‖(2:ℂ)^bits‖ = (2:ℝ)^bits by simp,← norm_mul,mul_sub,
      ← show w.embedding ((2:F)^bits) = (2:ℂ)^bits by rw [map_pow,map_ofNat], ← map_mul,ey]
    rw [map_pow,map_ofNat]
    simpa using (hw w).trans he
  refine ⟨y,fun v => by rw [ey]; exact hx v (by simp),?_,fun g => (hg y g).trans_le (h _)⟩
  intro w
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add (h w) (hb w)).trans (add_comm ε A).le)
#print axioms centerConjRound
end
end Q484.JointCrystal
