import Q484.HeightFull.MarkedUnitRow

namespace Q484.Height.MarkedUnit
open NumberField Filter MvPolynomial Real
variable {K I J D : Type} [Field K] [NumberField K] [Finite J] [Finite D]

def SelectedBound (P : D → MvPolynomial (Fin 3 × I) K) (b : J → Kˣ)
    (L : Type) [NormedField L] [Algebra K L] (A : ℝ) : Prop :=
  ∀ {G : Type} [AddCommGroup G] (chart : G → J) (z : G → I → L),
    (∀ y i, ‖z y i‖ ≤ 1) →
    ∀ (t : J → G → Lˣ) (u : J → J → J → G → G → Lˣ) (Y₀ : G),
    (↑(t (chart Y₀) Y₀) = algebraMap K L (b (chart Y₀))) →
    (∀ y w, t (chart (y+w)) (y+w) =
      t (chart y) y * t (chart w) w * u (chart y) (chart w) (chart (y+w)) y w) →
    (∀ y w, let e := u (chart y) (chart w) (chart (y+w)) y w
      ∀ s : L, s = ↑e ∨ s = ↑e⁻¹ → ∃ d,
        s = aeval (fun i : Fin 3 × I => z (![y,w,y+w] i.1) i.2) (P d)) →
    ∀ (Y : G) (N a : ℕ), 0 < N → a ≤ N → N • Y = a • Y₀ →
      |log ‖(t (chart Y) Y : L)‖| ≤ A

theorem selected_uniform (P : D → MvPolynomial (Fin 3 × I) K) (b : J → Kˣ) :
    ∃ (A : ℝ) (B : FinitePlace K → ℝ), 0 ≤ A ∧ (∀ v, 0 ≤ B v) ∧
      (∀ᶠ v in cofinite, B v = 0) ∧
      (∀ [Algebra K ℂ], SelectedBound P b ℂ A) ∧
      ∀ (v : FinitePlace K) (r : ℝ), 0 < r →
        ∀ (L : Type) [NormedField L] [IsUltrametricDist L] [Algebra K L],
          (∀ x : K, ‖algebraMap K L x‖ = (v x)^r) → SelectedBound P b L (B v * r) := by
  let F : D ⊕ J ⊕ J → MvPolynomial (Fin 3 × I) K :=
    Sum.elim P (Sum.elim (fun j => C (b j : K)) (fun j => C (↑(b j)⁻¹ : K)))
  have localBound (L : Type) [NormedField L] [Algebra K L] (c : ℝ) (hc : 0 ≤ c)
      (h : ∀ d (x : Fin 3 × I → L), (∀ i, ‖x i‖ ≤ 1) → ‖aeval x (F d)‖ ≤ exp c) :
      SelectedBound P b L (3*c) := by
    intro G _ chart z hz t u Y₀ base law rep Y N a hn ha eq
    let v := NumberField.place (RingHom.id L)
    have hb : |modulus v (t (chart Y₀) Y₀)| ≤ c := by
      apply modulus_abs
      · change ‖(t (chart Y₀) Y₀ : L)‖ ≤ _
        rw [base]
        simpa [F] using h (.inr (.inl (chart Y₀))) (fun _ => 0) (by simp)
      · change ‖(↑(t (chart Y₀) Y₀)⁻¹ : L)‖ ≤ _
        rw [Units.val_inv_eq_inv_val,base]
        simpa [F] using h (.inr (.inr (chart Y₀))) (fun _ => 0) (by simp)
    have herr (y w : G) :
        |modulus v (t (chart (y+w)) (y+w)) - modulus v (t (chart y) y) -
          modulus v (t (chart w) w)| ≤ c := by
      rw [law,modulus_mul,modulus_mul,show ∀ x y z : ℝ, x+y+z-x-y=z by intros; ring]
      let e := u (chart y) (chart w) (chart (y+w)) y w
      have he (s : L) (hs : s = ↑e ∨ s = ↑e⁻¹) : ‖s‖ ≤ exp c := by
        obtain ⟨d,rfl⟩ := rep y w s hs
        exact h (.inl d) _ (fun i => hz _ _)
      exact modulus_abs v e (he _ (.inl rfl)) (he _ (.inr rfl))
    exact (marked_unit_bound (fun y => modulus v (t (chart y) y)) hc herr Y Y₀ hn ha eq).trans
      (by linarith)
  obtain ⟨n,c,b',hc,hb,h0,arch,fin⟩ := Q484.AddChange.eval_bounds F
  refine ⟨3*log c,fun v => 3*log (b' v),mul_nonneg (by norm_num) (Real.log_nonneg hc),
    fun v => mul_nonneg (by norm_num) (Real.log_nonneg (hb v)),
    h0.mono (fun v h => by simp [h]),?_,?_⟩
  · intro alg
    apply localBound ℂ _ (Real.log_nonneg hc)
    intro d x hx
    rw [Real.exp_log (zero_lt_one.trans_le hc)]
    simpa using arch d x 1 le_rfl hx
  · intro v r hr L _ _ _ ext
    rw [mul_assoc]
    apply localBound L _ (mul_nonneg (Real.log_nonneg (hb v)) hr.le)
    intro d x hx
    rw [← Real.rpow_def_of_pos (zero_lt_one.trans_le (hb v))]
    simpa using fin v r hr L ext d x 1 le_rfl hx

end Q484.Height.MarkedUnit
