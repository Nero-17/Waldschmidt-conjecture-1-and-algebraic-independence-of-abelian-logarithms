import Q484.MixedFull.IntegerTorusClose
import Q484.MixedFull.JetConvolution

namespace Q484.Mixed
open MvPolynomial NormedSpace
open scoped Classical
set_option maxHeartbeats 2200000
variable {F L I T : Type} [Field F] [Fintype I] [Fintype T] {d : ℕ}
    [NormedField L] [CharZero L] [CompleteSpace L] [IsUltrametricDist L]

theorem trueProductBound (σ : F →+* L) {p N : ℕ} (hp : p.Prime)
    (hpv : ‖(p : L)‖ = (p:ℝ)⁻¹)
    (point : I ⊕ T → L) (hu : ∀ i, ‖point (.inr i)‖ ≤ (p:ℝ)⁻¹ / 2)
    (a : T → ℤ) (hN : ¬ p ∣ N) (j : ℕ)
    (ζ : T → Fˣ) (hζ : ∀ i, (ζ i : F) ^ N = 1) (y : T → Fˣ)
    (hy : ∀ i, σ (y i : F) = exp (((j : L) / (N : L)) * point (.inr i)) * σ (ζ i : F))
    (t : Fin d) (w : Fin d → ℤ)
    (first : (Fin d → ℕ) → F) (P : (Fin d → ℕ) → MvPolynomial (I ⊕ T) F)
    {J cut : ℕ} (hc : J ≤ cut) {B : ℝ} (hB : 0 ≤ B) :
    let φ := (eval point).comp (MvPolynomial.map σ)
    let second := torusJet y a (fun i => (w i : F))
    (∀ k, (∑ i, k i) ≤ J →
      ‖σ (first k) - φ (P k)‖ ≤ B * (1/2:ℝ)^(cut+1) * (p:ℝ)^J ∧
      ‖φ (P k)‖ ≤ B * (p:ℝ)^J) →
    ∀ k, (∑ i, k i) ≤ J →
      ‖σ (jetConvolution first second k)‖ ≤ B * (p:ℝ)^(2*J) := by
  intro φ second ha k hk
  have pn : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hr : 0 < (p:ℝ)⁻¹ := inv_pos.mpr (zero_lt_one.trans pn)
  have hr1 := inv_lt_one_of_one_lt₀ pn
  letI : NontriviallyNormedField L :=
    { (inferInstance : NormedField L) with non_trivial := ⟨(p : L)⁻¹, by
        rw [norm_inv, hpv, inv_inv]; exact pn⟩ }
  have hrad : ((p:ℝ)⁻¹)^(p-1) ≤ ‖(p:L)‖ := by
    rw [hpv]
    have htwo := hp.two_le
    simpa using pow_le_pow_of_le_one hr.le hr1.le (show 1 ≤ p-1 by omega)
  have hw : 1 ≤ (p:ℝ)*(p:ℝ)⁻¹ := (mul_inv_cancel₀ (zero_lt_one.trans pn).ne').ge
  have hfirst (i : Fin d → ℕ) (hi : (∑ j, i j) ≤ J) : ‖σ (first i)‖ ≤ B * (p:ℝ)^J := by
    obtain ⟨h₁,h₂⟩ := ha i hi
    have hε : (1/2:ℝ)^(cut+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      _ = ‖σ (first i) - φ (P i) + φ (P i)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (h₁.trans (mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hB hε) (by positivity))) h₂)
  rw [show 2*J = J+J by omega,pow_add,← mul_assoc]
  simp only [jetConvolution,map_sum,map_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro i hi
  have hi' := (Finset.sum_le_sum (fun j _ => (Finset.mem_Iic.mp hi) j)).trans hk
  have ht := (integerTorusClose σ hp (hpv.trans_lt hr1) hr hr1.le hrad
    (fun i => point (.inl i)) (fun i => point (.inr i)) hu a hN j ζ hζ y hy t w i hi' hc pn.le hw).2
  rw [norm_mul]
  exact mul_le_mul (hfirst (k-i) ((Finset.sum_le_sum (fun j _ => Nat.sub_le (k j) (i j))).trans hk))
    ht (norm_nonneg _) (by positivity)

#print axioms trueProductBound
end Q484.Mixed

