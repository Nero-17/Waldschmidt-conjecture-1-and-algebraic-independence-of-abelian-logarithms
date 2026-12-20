import Q484.HeightFull.MarkedUnitGraph
namespace Q484.Height.MarkedUnit
open NumberField Filter MvPolynomial Real

variable {K L I D J : Type} [Field K] [NumberField K] [NormedField L] [Algebra K L]
  [Fintype D] [Finite J]
  (C : MvPolynomial Unit K) (R : J → Type) [∀ j, CommRing (R j)] [∀ j, Algebra K (R j)]
  (q : ∀ j, MvPolynomial (I ⊕ D ⊕ D) K →ₐ[K] R j)

def LocalGraph (s : ∀ j, (R j)ˣ) (B H : ℝ) {F : Type} [Field F] (σ : F →+* L) (w : F) : Prop :=
  ∃ (u : Lˣ) (j : J) (z : I → L) (x y : D → L) (pt : R j →ₐ[K] L) (t : Lˣ),
    (u : L) = σ w ∧ (∀ i, ‖z i‖ ≤ 1) ∧ rowLambda x ≤ H ∧
    (∀ i, y i ^ 2 = aeval (fun _ => x i) C) ∧
    (∀ i, pt (q j (X i)) = Sum.elim z (Sum.elim x y) i) ∧
    (u : L) = ↑t * pt ↑(s j) ∧ |log ‖(t : L)‖| ≤ B

private theorem scaled_evalCost {B T : Type} [Finite B] (P : B → MvPolynomial T K) :
    ∃ (n : ℕ) (c : ℝ) (b : FinitePlace K → ℝ),
      0 ≤ c ∧ (∀ v, 0 ≤ b v) ∧ (∀ᶠ v in cofinite, b v = 0) ∧
      (∀ [Algebra K ℂ], EvalCost P ℂ c n) ∧
      ∀ (v : FinitePlace K) (r : ℝ), 0 < r → ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
        (∀ z : K, ‖algebraMap K L z‖ = (v z)^r) → EvalCost P L (b v * r) n := by
  obtain ⟨n,c,b,hc,hb,h0,ha,hf⟩ := Q484.AddChange.eval_bounds P
  refine ⟨n,log c,fun v => log (b v),Real.log_nonneg hc,fun v => Real.log_nonneg (hb v),
    h0.mono (fun _ h => by simp [h]),?_,?_⟩
  · intro alg a x R hr hx
    rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le hc),Real.exp_nat_mul]
    exact ha a x _ (Real.one_le_exp hr) hx
  · intro v r hr0 L _ _ _ hv a x R hr hx
    rw [Real.exp_add, ← Real.rpow_def_of_pos (zero_lt_one.trans_le (hb v)),Real.exp_nat_mul]
    exact hf v r hr0 L hv a x _ (Real.one_le_exp hr) hx

theorem geometric_rows (closed : ∀ j, Function.Surjective (q j)) (s : ∀ j, (R j)ˣ)
    (B : FinitePlace K → ℝ) (hB : ∀ᶠ v in cofinite, B v = 0) (A : ℝ) :
    ∃ (M : ℕ) (loss : FinitePlace K → ℝ) (arch : ℝ), (∀ᶠ v in cofinite, loss v = 0) ∧
      (∀ v, 0 ≤ loss v) ∧ 0 ≤ arch ∧
      (∀ (v : FinitePlace K) (r : ℝ), 0 < r → ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
      (∀ z : K, ‖algebraMap K L z‖ = (v z)^r) →
      ∀ (F : Type) [Field F] (σ : F →+* L) (w : F) (H : ℝ),
      LocalGraph C R q s (B v * r) H σ w →
      log (max 1 (max ‖σ w‖ ‖σ w⁻¹‖)) ≤ loss v * r + M * H) ∧
      (∀ [Algebra K ℂ] (F : Type) [Field F] (σ : F →+* ℂ) (w : F) (H : ℝ),
      LocalGraph C R q s A H σ w →
      log (max 1 (max ‖σ w‖ ‖σ w⁻¹‖)) ≤ arch + M * H) := by
  obtain ⟨P,hP⟩ := closed_representatives R q closed s
  obtain ⟨n,d,c,hd,hc,hc0,dc,ec⟩ := scaled_evalCost (fun _ : Unit => C)
  obtain ⟨m,a,b,ha,hb,hb0,da,ep⟩ := scaled_evalCost P
  have aux : ∀ (L : Type) [NormedField L] [Algebra K L] (r k l : ℝ), 0 ≤ k →
      EvalCost (fun _ : Unit => C) L k n → EvalCost P L l m →
      ∀ (F : Type) [Field F] (σ : F →+* L) (w : F) (H : ℝ),
      LocalGraph C R q s r H σ w →
      log (max 1 (max ‖σ w‖ ‖σ w⁻¹‖)) ≤ max 0 (r+l+m*k) + (↑(m*(2*n+2) : ℕ) : ℝ) * H := by
    intro L _ _ r k l hk ek el F _ σ w H hg
    obtain ⟨u,j,z,x,y,pt,t,hw,hz,hx,hcurve,hev,hu,ht⟩ := hg
    let e := Units.map pt.toMonoidHom (s j)
    have hr : ∀ w : L, w = ↑e ∨ w = ↑e⁻¹ → ∃ i, w = aeval (Sum.elim z (Sum.elim x y)) (P i) :=
      hP L j pt _ hev
    have h := row_bound C P k l hk n m ek el z hz x y hcurve e hr t u (Units.ext hu) r ht
    rw [map_inv₀, ← hw, ← Units.val_inv_eq_inv_val]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    exact h.trans (add_le_add (le_max_right _ _) (mul_le_mul_of_nonneg_left hx (by positivity)))
  refine ⟨m*(2*n+2),fun v => max 0 (B v + b v + m * c v),max 0 (A+a+m*d),?_,
    fun _ => le_max_left _ _,le_max_left _ _,?_,?_⟩
  · filter_upwards [row_loss_cofinite hB hb0 hc0 m] with v hv
    simp [hv]
  · intro v r hr L _ _ _ hv
    have he : max 0 (B v + b v + m * c v) * r = max 0 (B v * r + b v * r + m * (c v * r)) := by
      rw [max_mul_of_nonneg _ _ hr.le, zero_mul, add_mul, add_mul, mul_assoc]
    rw [he]
    exact aux L _ _ _ (mul_nonneg (hc v) hr.le) (ec v r hr L hv) (ep v r hr L hv)
  · intro alg
    exact aux ℂ _ _ _ hd dc da

end Q484.Height.MarkedUnit

