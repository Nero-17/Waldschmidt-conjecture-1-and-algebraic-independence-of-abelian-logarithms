import Q484.HeightFull.TwistMarkedField
import Q484.HeightFull.TwistIsometry
import Q484.HeightFull.TwistLog

namespace Q484.Height
open NormedSpace WeierstrassCurve.Affine
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem twist_log_principal (log : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (localInv : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y)
    (x : ℚ_[p]) (hx : ‖x-1‖ ≤ twistRadius p) :
    ‖log x‖ ≤ ‖x-1‖ ∧ exp (log x) = x := by
  obtain ⟨y,hy,rfl⟩ := twist_exp_surj x hx
  obtain ⟨r,hr,inv⟩ := localInv
  obtain ⟨a,ha,ha1,_⟩ := twist_radius_inside (p := p)
  have hne : exp y ≠ 0 := by
    intro h
    rw [h,zero_sub,norm_neg,norm_one] at hx
    exact ha.not_ge (ha1.trans hx)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hr (Padic.norm_p_lt_one (p := p))
  have h : ‖((p^k : ℕ) : ℚ_[p])*y‖ < r := by
    rw [norm_mul,Nat.cast_pow,norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hy.trans (ha.le.trans ha1))) hk
  have he := inv _ h
  rw [twist_exp_powers _ hy,power _ hne] at he
  have hn : ((p^k : ℕ) : ℚ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero k (Fact.out : p.Prime).ne_zero)
  rw [mul_left_cancel₀ hn he,twist_exp_dist _ hy]
  exact ⟨le_rfl,rfl⟩

theorem twist_log_nonempty (p : ℕ) [Fact p.Prime] :
    ∃ log : ℚ_[p] → ℚ_[p],
      (∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x) ∧
      (∀ x, ‖x-1‖ ≤ twistRadius p → ‖log x‖ ≤ ‖x-1‖ ∧ exp (log x) = x) :=
  twist_log_exists twist_exp_dist twist_exp_isometry twist_exp_surj

theorem twist_normalized_field {p : ℕ} [Fact p.Prime]
    {K L C I J : Type} [Field K] [Field L] [Field C] [IsAlgClosed L] [CharZero K]
    [DecidableEq K] [DecidableEq L] [Algebra K L] [Algebra.IsAlgebraic K L]
    (ground : IntermediateField K L) [FiniteDimensional K ground]
    (ι : L →+* C) (localMap : ℚ_[p] →+* C)
    (log : ℚ_[p] → ℚ_[p])
    (power : ∀ x : ℚ_[p], x ≠ 0 → ∀ n : ℕ, log (x ^ n) = n * log x)
    (localInv : ∃ r : ℝ, 0 < r ∧ ∀ y : ℚ_[p], ‖y‖ < r → log (exp y) = y)
    (U tq : J → ℚ_[p]) (hu : ∀ i, ‖U i‖ = 1) (ht : ∀ i, ‖tq i‖ ≤ twistRadius p)
    (W : WeierstrassCurve.Affine K) (P : I → W.Point) {B : ℕ} (bound : finiteKummerBound W L P B) :
    ∃ (F : IntermediateField K L) (_ : FiniteDimensional K F), Normal K F ∧ ground ≤ F ∧
      (∀ N : ℕ, 0 < N → ∀ Q : I → Point (W.baseChange L),
        (∀ i, N • Q i = weierstrassBasePoint W L (P i)) →
        ∃ H : AddSubgroup (I → killedBy N (Point (W.baseChange L))),
          0 < H.index ∧ H.index ≤ Module.finrank K F * B ∧
          ∀ t ∈ H, ∃ g : weierstrassKernel W L N, g.val ∈ F.fixingSubgroup ∧ ∀ i,
            Point.map (W' := W) g.val.toAlgHom (Q i) - Q i = (t i).val) ∧
      ∃ (u : J → Fˣ) (r : ℝ), (∀ i, u i ^ twistOrder p = 1) ∧
        (∀ i, ‖log (U i) + tq i‖ < r) ∧ r < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1)) ∧
        ∀ σ : L →+* C, (∀ a : F, σ (algebraMap F L a) = ι (algebraMap F L a)) →
          ∀ i, localMap (U i) / σ (algebraMap F L (u i : F)) * localMap (exp (tq i)) =
            localMap (exp (log (U i) + tq i)) := by
  exact twist_marked_field ground ι localMap log exp power (twist_log_principal log power localInv)
    twist_exp_powers twist_exp_plus U tq hu ht W P bound

#print axioms twist_normalized_field
#print axioms twist_log_nonempty
end
end Q484.Height
