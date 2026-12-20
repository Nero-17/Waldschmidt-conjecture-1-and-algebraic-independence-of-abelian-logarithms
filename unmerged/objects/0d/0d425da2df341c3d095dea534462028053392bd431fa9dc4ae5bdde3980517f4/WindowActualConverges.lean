import Q484.SingleCrystal.WindowActualSecond
import Q484.SingleCrystal.WindowIndependent
import Q484.SingleCrystal.WindowIntegral
namespace Q484.JointCrystal
open PowerSeries Filter Topology Q484.Signed Q484.Height WeierstrassCurve.Affine
open scoped TensorProduct
set_option maxHeartbeats 2800000
set_option Elab.async false

theorem windowActualConverges {K : Type} [NontriviallyNormedField K]
    [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    (P : PowerSeries K) (q : K) (hn : bernardiSum P q ≠ 0) :
    Summable (fun n => PowerSeries.coeff n (bernardiSeries P) * q^n) ∧
    Summable (fun n => PowerSeries.coeff n (derivative (bernardiSeries P)) * q^n) := by
  have hs : Summable (fun n => PowerSeries.coeff n (bernardiSeries P) * q^n) :=
    Classical.byContradiction fun h => hn (tsum_eq_zero_of_not_summable h)
  refine ⟨hs,?_⟩
  by_cases hq : q = 0
  · subst q
    exact summable_of_ne_finset_zero (s := {0}) fun n h => by
      rw [zero_pow (by simpa using h : n ≠ 0),mul_zero]
  have ht := (hs.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)).div_const q
  rw [zero_div] at ht
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero,Nat.cofinite_eq_atTop,
    tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) ?_ (tendsto_zero_iff_norm_tendsto_zero.mp ht)
  intro n
  simp only [Function.comp_apply,coeff_derivative,pow_succ,← mul_assoc,mul_div_cancel_right₀ _ hq]
  rw [mul_right_comm,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by
    simpa only [Nat.cast_add,Nat.cast_one] using IsUltrametricDist.norm_natCast_le_one K (n+1))

variable (W : WeierstrassCurve.Affine ℤ)
private theorem windowSecondCoord (A : BernardiRationalPoints W)
    (h : A + A ≠ 0) : 2 * bernardiY A + (W.a₁ : ℚ) * bernardiX A + (W.a₃ : ℚ) ≠ 0 := by
  intro he
  apply h
  apply eq_neg_iff_add_eq_zero.mp
  cases A with
  | zero => rfl
  | some x y h =>
    rw [Point.neg_some, Point.some.injEq, WeierstrassCurve.Affine.negY]
    refine ⟨rfl,?_⟩
    change y = -y - (W.a₁ : ℚ)*x - (W.a₃ : ℚ)
    simp only [bernardiY,bernardiX] at he
    linarith

private theorem windowSecondX (A B : BernardiRationalPoints W)
    (ha : A ≠ 0) (hb : B ≠ 0) (h : bernardiX A = bernardiX B) :
    B = A ∨ B = -A := by
  cases A with
  | zero => exact (ha rfl).elim
  | some x y g =>
    cases B with
    | zero => exact (hb rfl).elim
    | some u v k => exact (Point.X_eq_iff (h₁:=k) (h₂:=g)).mp (Eq.symm h)

theorem windowSecondAvoid (A : BernardiRationalPoints W)
    (hn : ∀ n : ℕ, 0 < n → n • A ≠ 0) :
    ∀ᶠ m : ℕ in atTop, windowActualParameter W (m • A) ≠ 0 := by
  have hx : ∀ᶠ m : ℕ in atTop, bernardiX (m • A) + (W.b₂ : ℚ)/12 ≠ 0 := by
    by_cases h : ∃ n : ℕ, 0 < n ∧ bernardiX (n • A) + (W.b₂ : ℚ)/12 = 0
    · obtain ⟨n,hn',he⟩ := h
      filter_upwards [eventually_gt_atTop n] with m hm
      intro hz
      rcases windowSecondX W _ _ (hn n hn') (hn m (by omega)) (by linarith) with h|h
      · apply hn (m-n) (by omega)
        apply add_right_cancel (b:=n • A)
        rw [← add_smul,Nat.sub_add_cancel hm.le,h,zero_add]
      · exact hn (m+n) (by omega) (by rw [add_smul,h,neg_add_cancel])
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact fun e => h ⟨m,hm,e⟩
  filter_upwards [hx,eventually_gt_atTop 0] with m hm hm'
  exact div_ne_zero (mul_ne_zero (by norm_num) hm)
    (windowSecondCoord W _ (by rw [← add_smul]; exact hn _ (by omega)))

#print axioms windowSecondAvoid
#print axioms windowActualConverges
end Q484.JointCrystal
