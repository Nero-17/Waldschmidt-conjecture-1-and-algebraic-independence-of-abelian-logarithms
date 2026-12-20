import Q484.HeightFull.MarkedUnitFiber
import Q484.AddChange.Eval
namespace Q484.Height.MarkedUnit
open NumberField Filter MvPolynomial Real

variable {K L I D A : Type} [Field K] [NumberField K] [NormedField L] [Algebra K L]
  [Fintype D] [Finite A]

noncomputable def rowLambda (x : D → L) : ℝ := ∑ i, log (max 1 ‖x i‖) / 2

theorem rowLambda_nonneg (x : D → L) : 0 ≤ rowLambda x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (Real.log_nonneg (le_max_left _ _)) (by norm_num)

theorem rowLambda_bound (x : D → L) (i : D) : ‖x i‖ ≤ exp (2 * rowLambda x) := by
  have h : log (max 1 ‖x i‖) / 2 ≤ rowLambda x :=
    Finset.single_le_sum (f := fun i => log (max 1 ‖x i‖) / 2)
      (fun j _ => div_nonneg (Real.log_nonneg (le_max_left _ _)) (by norm_num)) (Finset.mem_univ i)
  refine (le_max_right (1 : ℝ) _).trans ?_
  exact (Real.log_le_iff_le_exp (by positivity)).mp (by linarith)

def EvalCost {B T : Type} (P : B → MvPolynomial T K) (L : Type) [NormedField L] [Algebra K L]
    (c : ℝ) (n : ℕ) : Prop :=
  ∀ a (x : T → L) (R : ℝ), 0 ≤ R → (∀ i, ‖x i‖ ≤ exp R) →
    ‖aeval x (P a)‖ ≤ exp (c + n * R)

theorem evalCost_exists {B T : Type} [Finite B] (P : B → MvPolynomial T K) :
    ∃ (n : ℕ) (c : ℝ) (b : FinitePlace K → ℝ),
      0 ≤ c ∧ (∀ v, 0 ≤ b v) ∧ (∀ᶠ v in cofinite, b v = 0) ∧
      (∀ [Algebra K ℂ], EvalCost P ℂ c n) ∧
      ∀ v : FinitePlace K, ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = v z) → EvalCost P L (b v) n := by
  obtain ⟨n,c,b,hc,hb,h0,ha,hf⟩ := Q484.AddChange.eval_bounds P
  refine ⟨n,log c,fun v => log (b v),Real.log_nonneg hc,fun v => Real.log_nonneg (hb v),
    h0.mono (fun _ h => by simp [h]),?_,?_⟩
  · intro alg a x R hr hx
    rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le hc),Real.exp_nat_mul]
    exact ha a x _ (Real.one_le_exp hr) hx
  · intro v L _ _ _ hv a x R hr hx
    rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le (hb v)),Real.exp_nat_mul]
    simpa using hf v 1 zero_lt_one L (fun z => by simpa using hv z) a x _ (Real.one_le_exp hr) hx

theorem row_transition (C : MvPolynomial Unit K) (P : A → MvPolynomial (I ⊕ D ⊕ D) K)
    (c b : ℝ) (hc : 0 ≤ c) (n m : ℕ)
    (ec : EvalCost (fun _ : Unit => C) L c n) (ep : EvalCost P L b m)
    (z : I → L) (hz : ∀ i, ‖z i‖ ≤ 1) (x y : D → L)
    (curve : ∀ i, y i ^ 2 = aeval (fun _ => x i) C)
    (s : Lˣ) (rep : ∀ w : L, w = ↑s ∨ w = ↑s⁻¹ →
      ∃ a, w = aeval (Sum.elim z (Sum.elim x y)) (P a)) :
    |log ‖(s : L)‖| ≤ b + m * (c + (2*n+2) * rowLambda x) := by
  have hl := rowLambda_nonneg x
  have hX := rowLambda_bound x
  have hR : 2 * rowLambda x ≤ c + (2*(n : ℝ)+2)*rowLambda x := by
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hl]
  have hm : 1 ≤ exp (c + (2*(n : ℝ)+2)*rowLambda x) := Real.one_le_exp (by positivity)
  have hr (i : I ⊕ D ⊕ D) :
      ‖Sum.elim z (Sum.elim x y) i‖ ≤ exp (c + (2*(n : ℝ)+2)*rowLambda x) := by
    rcases i with i|i|i
    · exact (hz i).trans hm
    · exact (hX i).trans (Real.exp_le_exp.mpr hR)
    · have h := ec () (fun _ => x i) (2 * rowLambda x) (by positivity) (fun _ => hX i)
      rw [← curve i,norm_pow] at h
      have he := h.trans (Real.exp_le_exp.mpr
        (show c + n * (2 * rowLambda x) ≤ c + (2*(n : ℝ)+2)*rowLambda x by linarith))
      change ‖y i‖ ≤ _
      nlinarith
  have hh (w : L) (hw : w = ↑s ∨ w = ↑s⁻¹) :
      ‖w‖ ≤ exp (b + m * (c + (2*n+2) * rowLambda x)) := by
    obtain ⟨a,rfl⟩ := rep w hw
    exact ep a _ _ (by positivity) hr
  exact modulus_abs (NumberField.place (RingHom.id L)) s (hh _ (.inl rfl)) (hh _ (.inr rfl))

end Q484.Height.MarkedUnit
