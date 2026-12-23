import Q484.Arch.Series

namespace Q484.Arch

/-- Boundary data for one successive difference on the same polytorus. -/
def N6JetBoundary {n : ℕ} (r : ℝ) (B : ℕ)
    (a b : (Fin n → ℕ) → ℂ) (f : (Fin n → ℂ) → ℂ) : Prop :=
  Summable (fun j => ‖(a j - b j) * (r : ℂ) ^ (∑ i, j i)‖) ∧
  (∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) →
    HasSum (fun j => (a j - b j) * (r : ℂ) ^ (∑ i, j i) *
      ∏ i, z i ^ j i) (f z)) ∧
  ∀ z : Fin n → ℂ, (∀ i, ‖z i‖ = 1) → ‖f z‖ ≤ (2 : ℝ) ^ (-(B : ℤ))

private theorem n6JetBits (s d h J B T : ℕ) (r : ℝ) (hr : 0 < r)
    (hs : s ≤ 2^d) (hh : 1/r ≤ 2^h) (hb : T+d+h*J+2 ≤ B) :
    (s:ℝ) * ((2:ℝ)^(-(B:ℤ)) / r^J) ≤ (2:ℝ)^(-(T:ℤ)) / 4 := by
  have hcard : (s:ℝ) ≤ 2^d := by exact_mod_cast hs
  have hrad : (1/r)^J ≤ (2:ℝ)^(h*J) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) hh J
  rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
  calc
    _ = ((s:ℝ) * (1/r)^J) / 2^B := by rw [div_pow,one_pow]; ring
    _ ≤ ((2:ℝ)^d * 2^(h*J)) / 2^B :=
      div_le_div_of_nonneg_right (mul_le_mul hcard hrad (by positivity) (by positivity))
        (by positivity)
    _ = (2:ℝ)^(d+h*J) / 2^B := by rw [pow_add]
    _ ≤ (2:ℝ)^(d+h*J) / 2^(T+d+h*J+2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ (by norm_num) hb)
    _ = ((2:ℝ)^T)⁻¹ / 4 := by
      simp only [pow_add]
      field_simp
      <;> ring

/- N6Jet, TeX 868. Supply S,J,d from the monomial space, r,h from the
   retained tube and B from the precision choice. Discharge ab,bc,ce with
   the section, truncation and rounding expansions and uniform boundary
   bounds for the actual row. No operator comparison is an input. -/
theorem n6ThreeLossJetBudget {n : ℕ} (S : Finset (Fin n → ℕ))
    (a b c e : (Fin n → ℕ) → ℂ) (f g u : (Fin n → ℂ) → ℂ)
    (J d h B T : ℕ) (hj : ∀ k ∈ S, (∑ i, k i) ≤ J)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hs : S.card ≤ 2^d) (hh : 1/r ≤ 2^h) (hb : T+d+h*J+2 ≤ B)
    (ab : N6JetBoundary r B a b f) (bc : N6JetBoundary r B b c g)
    (ce : N6JetBoundary r B c e u) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S a) -
      Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S e)‖ ≤
        (2 : ℝ)^(-(T:ℤ)) := by
  let op := fun w : (Fin n → ℕ) → ℂ =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ↥S) (jetMulMatrix S w)
  have step (v w : (Fin n → ℕ) → ℂ) (z : (Fin n → ℂ) → ℂ)
      (bound : N6JetBoundary r B v w z) :
      dist (op v) (op w) ≤ (2:ℝ)^(-(T:ℤ)) / 4 := by
    rw [dist_eq_norm]
    exact (jet_series_error S v w z J hj r hr hr' (B := (2:ℝ)^(-(B:ℤ)))
      (by positivity) bound.1 bound.2.1 bound.2.2).trans
        (n6JetBits S.card d h J B T r hr hs hh hb)
  change ‖op a - op e‖ ≤ _
  rw [← dist_eq_norm]
  refine (dist_triangle (op a) (op b) (op e)).trans ?_
  have tr := dist_triangle (op b) (op c) (op e)
  linarith only [tr, step a b f ab, step b c g bc, step c e u ce,
    show 0 ≤ (2:ℝ)^(-(T:ℤ)) by positivity]

#print axioms n6ThreeLossJetBudget
end Q484.Arch
