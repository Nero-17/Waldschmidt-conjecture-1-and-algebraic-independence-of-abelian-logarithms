import Q484.JointCrystal.Entry75JinPureCosts
import Q484.Local.CoefficientHeight
namespace Q484.HeightGrid
open Q484 Q484.Local Q484.Division Q484.Crystal NumberField
variable {F I S Atom Term : Type} [Field F] [NumberField F]
    {d J : ℕ}

theorem chosenJinEnvelopeToPure
    (support : S → (Fin d → ℕ) → Finset Term)
    (coeff : S → (Fin d → ℕ) → Term → F)
    (words : S → (Fin d → ℕ) → Term → List Atom)
    (pure : I → Atom → F) (H : ℝ)
    (henv : ∀ i, jointEnvelope (K := F) (fun z => ∃ a, pure i a = z) H)
    (r : ℕ)
    (hlen : ∀ u k, (∑ j, k j) ≤ J → ∀ t ∈ support u k, (words u k t).length ≤ r)
    (N : ℕ) (hN : 1 ≤ N)
    (hcard : ∀ u k, (∑ j, k j) ≤ J → (support u k).card ≤ N)
    (G : ℝ) (hcoef : jointEnvelope (K := F)
      (fun z => ∃ u k, (∑ j, k j) ≤ J ∧ ∃ t ∈ support u k, coeff u k t = z) G) :
    ∀ i : I, ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ v, 0 ≤ a v) ∧
      (∀ v : FinitePlace F,
        jinPureBounds support coeff words (pure i) J v (Real.exp (f v)) false) ∧
      (∀ v : InfinitePlace F,
        jinPureBounds support coeff words (pure i) J
          (fun z => ‖v.embedding z‖) (Real.exp (a v)) true) ∧
      ∀ s, coefficientCost s f a ≤ G + r * H +
        ∑ v : InfinitePlace F, (v.mult : ℝ) / Module.finrank ℚ F * Real.log N := by
  intro i
  obtain ⟨f,a,hf,ha,hfin,hinf,hcost⟩ := henv i
  obtain ⟨g,b,hg,hb,gfin,ginf,gcost⟩ := hcoef
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun v => g v + r * f v,fun v => b v + r * a v + Real.log N,
    fun v => add_nonneg (hg v) (mul_nonneg (by positivity) (hf v)),
    fun v => add_nonneg (add_nonneg (hb v) (mul_nonneg (by positivity) (ha v))) (Real.log_nonneg hn),?_,?_,?_⟩
  · intro v
    exact ⟨r,Real.exp (f v),Real.exp (g v),Real.one_le_exp (hf v),by positivity,
      fun w => hfin v _ ⟨w,rfl⟩,fun u k hk => ⟨fun t ht => ⟨gfin v _ ⟨u,k,hk,t,ht,rfl⟩,hlen u k hk t ht⟩,
        by simp [Real.exp_add,Real.exp_nat_mul]⟩⟩
  · intro v
    refine ⟨r,Real.exp (a v),Real.exp (b v),Real.one_le_exp (ha v),by positivity,
      fun w => hinf v _ ⟨w,rfl⟩,fun u k hk => ⟨fun t ht => ⟨ginf v _ ⟨u,k,hk,t,ht,rfl⟩,hlen u k hk t ht⟩,?_⟩⟩
    rw [Real.exp_add,Real.exp_log (by linarith : (0:ℝ) < N), Real.exp_add, Real.exp_nat_mul, mul_comm _ (N:ℝ)]
    simp only [if_true]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard u k hk) (by positivity)
  · intro s
    refine le_trans ?_ (add_le_add (add_le_add (gcost s) (mul_le_mul_of_nonneg_left (hcost s) (Nat.cast_nonneg r))) le_rfl)
    unfold coefficientCost
    simp only [mul_add, Finset.sum_add_distrib, add_div, mul_div_assoc, mul_left_comm _ (r : ℝ), ← Finset.mul_sum]
    apply le_of_eq
    ring
#print axioms chosenJinEnvelopeToPure
end Q484.HeightGrid





