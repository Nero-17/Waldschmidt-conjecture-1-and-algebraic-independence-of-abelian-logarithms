import Q484.ChartPhysical.MixedTaylor
import Q484.Readout.NodeMassScale

namespace Q484.ChartPhysical
open Filter Q484.Scales Q484.Readout Q484.PositiveSection Q484.Local Q484.Smooth MvPolynomial
open scoped Classical
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {σ : Type} [Fintype σ] {n dim : ℕ} {T : Type}
local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × σ)

theorem mixedMass (e : Fin dim ≃ Fin n ⊕ T) (P : Fin n → σ → MvPolynomial σ K)
    (q : MvPolynomial Σ₀ F) (ψ : F →+* ℂ) (A : ℕ) (z : Fin n ⊕ T → ℤ)
    {B M R : ℝ} {d Q : ℕ} (hB : 0 ≤ B)
    (hM : ∀ i j, simplexMass (MvPolynomial.map ψ (mixedFullField e P i j)) ≤ B)
    (hD : ∀ i j, (mixedFullField (F := F) e P i j).totalDegree ≤ d)
    (hq : simplexMass (MvPolynomial.map ψ q) ≤ M) (hQ : q.totalDegree ≤ Q)
    (hR : 1 ≤ R) (hz : ∀ i, |(z i : ℝ)| ≤ R) :
    let u := fun i => (z i : F)
    let p := nodeDiscPoly A (discParameter (u ∘ e))
      (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) q)
    p.totalDegree ≤ A + (Q + A*d) ∧
    simplexMass (MvPolynomial.map ψ p) ≤ ((discIndices dim A).card : ℝ) * (R^A *
      ((1 + (dim : ℝ) * (Fintype.card (Σ₀) * B * ((Q : ℝ) + d)))^A * M)) := by
  letI : Algebra K ℂ := (ψ.comp (algebraMap K F)).toAlgebra
  let D := zeroWordD (mixedFullField (F := F) e P)
  have hd := nodeDerivativeBound (A := A) (d := d) D q ψ hB
    (fun i j => by rw [show D i (MvPolynomial.X j) = _ from mixedFullField_X e P i j]; exact hM i j)
    (fun i j => by rw [show D i (MvPolynomial.X j) = _ from mixedFullField_X e P i j]; exact hD i j) hq hQ
  intro u p
  have hu (i : Fin dim) : ‖ψ ((u ∘ e) i)‖ ≤ R := by
    simpa only [u, Function.comp_apply, map_intCast, Complex.norm_intCast, ← Int.cast_abs,
      ← Int.natCast_natAbs, Int.cast_natCast] using hz (e i)
  refine ⟨nodeDiscPoly_degree A (discParameter (u ∘ e)) (nodeDerivativePolynomial D q)
    (fun a ha => (hd a ha).1), ?_⟩
  simp only [simplexMass, support_map_of_injective p ψ.injective, coeff_map]
  exact nodeDiscPoly_mass A (discParameter (u ∘ e)) (nodeDerivativePolynomial D q) ψ
    hR hu (fun a ha => (hd a ha).2)

theorem mixedMassScale {m D : ℕ → ℕ} (scale : PaperScale m D) {α B : ℝ}
    (hα : 0 ≤ α) (hB : 0 ≤ B) (e : Fin dim ≃ Fin n ⊕ T) (d a d₀ : ℕ) (σ : Type)
    [Fintype σ] :
    ∀ᶠ i in atTop,
    let R := smoothR (m i)
    let prec := precision α (m i) (D i)
    ∀ {K F : Type} [Field K] [Field F] [Algebra K F]
      (P : Fin n → σ → MvPolynomial σ K)
      (q : MvPolynomial (Unit ⊕ (Option (Fin dim) × σ)) F) (ψ : F →+* ℂ)
      (A Q : ℕ) (z : Fin n ⊕ T → ℤ),
      (∀ τ : F →+* ℂ, ∀ i j, simplexMass (MvPolynomial.map τ (mixedFullField e P i j)) ≤ B) →
      (∀ i j, (mixedFullField (F := F) e P i j).totalDegree ≤ d) →
      (∀ τ : F →+* ℂ, simplexMass (MvPolynomial.map τ q) ≤ (2:ℝ)^(prec * R^d₀)) →
      q.totalDegree ≤ Q → (A:ℝ) ≤ prec * R^d₀ → (Q:ℝ) ≤ prec * R^d₀ →
      (∀ j, |(z j:ℝ)| ≤ (m i:ℝ)^a) →
      let u := fun j => (z j : F)
      let p := nodeDiscPoly A (discParameter (u ∘ e))
        (nodeDerivativePolynomial (zeroWordD (mixedFullField (F := F) e P)) q)
      p.totalDegree ≤ A + (Q + A*d) ∧
      ((A + (Q + A*d) : ℕ):ℝ) ≤ prec * R^(d₀+7) ∧
      ∀ τ : F →+* ℂ, simplexMass (MvPolynomial.map τ p) ≤ (2:ℝ)^(prec * R^(d₀+7)) := by
  filter_upwards [nodeMassScale scale hα hB dim (Fintype.card (Unit ⊕ (Option (Fin dim) × σ))) d a d₀,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((d:ℝ)+2)),
    scale.m_top.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1)]
    with i hc hr hm hd
  intro R prec K F _ _ _ P q ψ A Q z hM hD hq hQ hA hQ' hz u p
  have hr' : (d:ℝ)+2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hp : 1 ≤ prec := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm)
    (Real.one_le_rpow (by exact_mod_cast hd) (by positivity))
  have hu := one_le_pow₀ (show 1 ≤ (m i:ℝ) by exact_mod_cast hm) (n := a)
  have hpoly (τ : F →+* ℂ) := mixedMass e P q τ A z hB (hM τ) hD (hq τ) hQ hu hz
  refine ⟨(hpoly ψ).1, ?_, ?_⟩
  · push_cast
    rw [pow_add R d₀ 7, ← mul_assoc]
    have h7 : (d:ℝ)+2 ≤ R^7 := hr'.trans (by
      simpa using pow_le_pow_right₀ hr1 (by decide : 1 ≤ 7))
    have h0 : 0 ≤ prec * R^d₀ := (Nat.cast_nonneg _).trans hA
    linarith only [hA, hQ', mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg d),
      mul_le_mul_of_nonneg_left h7 h0]
  · intro τ
    have hw : 1 ≤ (2:ℝ)^⌈R^2⌉₊ := one_le_pow₀ (by norm_num)
    refine (hpoly τ).2.trans ((le_mul_of_one_le_right
      ((simplexMass_nonneg _).trans (hpoly τ).2) (one_le_pow₀ hw (n := A + (Q + A*d)))).trans
      ((hc A Q ((2:ℝ)^(prec * R^d₀)) hA hQ' (by positivity) le_rfl).trans ?_))
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have h1 := one_le_mul_of_one_le_of_one_le hp (one_le_pow₀ hr1 (n := d₀+6))
    refine (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le.trans ?_
    rw [pow_succ R (d₀+6), ← mul_assoc]
    nlinarith

end Q484.ChartPhysical
