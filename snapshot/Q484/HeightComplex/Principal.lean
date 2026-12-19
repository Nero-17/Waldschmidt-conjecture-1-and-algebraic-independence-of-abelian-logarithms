import Q484.Readout.FlowMass

noncomputable section
namespace Q484.Height
open MvPolynomial Q484.Smooth Q484.Readout

variable {σ ι : Type*} [Fintype σ]

/-- The simple principal part for a nonzero shift. The inverse generator
is evaluated at 1/(wp(z)-wp(u)). -/
def simpleShift (y inv : σ) (b : ℂ) : MvPolynomial σ ℂ :=
  C (2 : ℂ)⁻¹ * (X y + C b) * X inv

def doubleShift (x y inv : σ) (a b : ℂ) : MvPolynomial σ ℂ :=
  simpleShift y inv b ^ 2 - X x - C a

omit [Fintype σ] in
theorem shift_values (x y inv : σ) (a b : ℂ) (z : σ → ℂ)
    (hi : z inv = (z x - a)⁻¹) :
    eval z (simpleShift y inv b) = (z y + b) / (2 * (z x - a)) ∧
    eval z (doubleShift x y inv a b) =
      ((z y + b) / (2 * (z x - a))) ^ 2 - z x - a := by
  have hs : eval z (simpleShift y inv b) = (z y + b) / (2 * (z x - a)) := by
    simp only [simpleShift, map_mul, map_add, eval_C, eval_X, hi, div_eq_mul_inv,
      mul_inv_rev]
    ring
  exact ⟨hs, by rw [doubleShift, map_sub, map_sub, map_pow, hs, eval_X, eval_C]⟩

def principalDeriv (V : σ → MvPolynomial σ ℂ) (p : MvPolynomial σ ℂ) :
    ℕ → MvPolynomial σ ℂ
  | 0 => p
  | n+1 => ∑ j, V j * pderiv j (principalDeriv V p n)

theorem principalDeriv_bounds (V : σ → MvPolynomial σ ℂ) {D : ℕ} {B : ℝ}
    (hb : 0 ≤ B) (hv : ∀ j, simplexMass (V j) ≤ B)
    (hd : ∀ j, (V j).totalDegree ≤ D) (p : MvPolynomial σ ℂ)
    (hp : p.totalDegree ≤ D) (n : ℕ) :
    (principalDeriv V p n).totalDegree ≤ (n+1)*D ∧
    simplexMass (principalDeriv V p n) ≤
      ((Fintype.card σ : ℝ)*B*D)^n * n.factorial * simplexMass p := by
  induction n with
  | zero => simp [principalDeriv, hp]
  | succ n ih =>
    rw [principalDeriv]
    constructor
    · apply totalDegree_finsetSum_le
      intro j _
      refine (totalDegree_mul _ _).trans ((Nat.add_le_add (hd j)
        ((flowDegree_partial _ _).trans ih.1)).trans ?_)
      rw [Nat.succ_mul (n+1)]
      omega
    · have hs := flowMass_step (RingHom.id ℂ) V hb
        (fun j => by simpa only [MvPolynomial.map_id] using hv j) (principalDeriv V p n)
      simp only [MvPolynomial.map_id] at hs
      refine hs.trans ?_
      have hc := Nat.cast_le (α := ℝ) |>.mpr ih.1
      push_cast at hc
      refine (mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity))
        ih.2 (simplexMass_nonneg _) (by positivity)).trans ?_
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      exact le_of_eq (by ring)

/-- One finite index for each retained higher pole term. Coefficients
include the signed inverse factorial, and the simple terms are handled
by taking order zero and the simple-shift seed. -/
theorem principal_truncation (V : σ → MvPolynomial σ ℂ) {D M : ℕ} {B A : ℝ}
    (hb : 0 ≤ B) (ha : 0 ≤ A) (hv : ∀ j, simplexMass (V j) ≤ B)
    (hd : ∀ j, (V j).totalDegree ≤ D)
    (s : Finset ι) (p : ι → MvPolynomial σ ℂ) (n : ι → ℕ) (c : ι → ℂ)
    (hp : ∀ i ∈ s, (p i).totalDegree ≤ D)
    (hn : ∀ i ∈ s, n i ≤ M)
    (hc : ∀ i ∈ s, ‖c i‖ * (n i).factorial * simplexMass (p i) ≤ A) :
    ∃ q : MvPolynomial σ ℂ, q.totalDegree ≤ (M+1)*D ∧
      simplexMass q ≤ s.card * (A * (max 1 ((Fintype.card σ : ℝ)*B*D))^M) ∧
      ∀ z : σ → ℂ, eval z q =
        ∑ i ∈ s, c i * eval z (principalDeriv V (p i) (n i)) := by
  refine ⟨∑ i ∈ s, C (c i) * principalDeriv V (p i) (n i), ?_, ?_, ?_⟩
  · apply totalDegree_finsetSum_le
    intro i hi
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (principalDeriv_bounds V hb hv hd _ (hp i hi) _).1.trans
      (Nat.mul_le_mul_right D (Nat.succ_le_succ (hn i hi)))
  · refine (simplexMass_sum _ _).trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    refine (simplexMass_mul _ _).trans ((mul_le_mul (simplexMass_C _)
      (principalDeriv_bounds V hb hv hd _ (hp i hi) _).2
      (simplexMass_nonneg _) (norm_nonneg _)).trans ?_)
    calc
      _ = ‖c i‖ * (n i).factorial * simplexMass (p i) *
          ((Fintype.card σ : ℝ)*B*D)^(n i) := by ring
      _ ≤ _ := mul_le_mul (hc i hi)
        ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) (hn i hi))) (by positivity) ha
  · intro z
    simp only [map_sum, map_mul, eval_C]

end Q484.Height
