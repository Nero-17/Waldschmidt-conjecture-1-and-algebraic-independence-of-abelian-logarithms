import Q484.JointCrystal.ManyNodeAwayPhysical
namespace Q484.JointCrystal
open Real
theorem manyNodeAwayPrice (M M₀ M₁ : ℕ) (P B D : ℝ)
    (hm : 0 < M) (h₀ : 0 < M₀) (h₁ : 0 < M₁) (hp : 0 ≤ P) (hb : 0 ≤ B) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      B*(1+log (M*N:ℕ))+(4*(log M₀+2*log (M*N:ℕ))+4*(log M₁+2*log (M*N:ℕ)))+
        P+66*D+15*log (M*N:ℕ) ≤ C*(1+log N) := by
  have hM := log_nonneg (show 1 ≤ (M:ℝ) by exact_mod_cast hm)
  have hM₀ := log_nonneg (show 1 ≤ (M₀:ℝ) by exact_mod_cast h₀)
  have hM₁ := log_nonneg (show 1 ≤ (M₁:ℝ) by exact_mod_cast h₁)
  let C := (B+31)*(1+log M)+4*log M₀+4*log M₁+P+66*D
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro N hn
  have hN := log_nonneg (show 1 ≤ (N:ℝ) by exact_mod_cast hn)
  have h : B+31 ≤ C := by unfold C; nlinarith
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  have h' := mul_le_mul_of_nonneg_right h hN
  unfold C at *
  linarith
#print axioms manyNodeAwayPrice
end Q484.JointCrystal
