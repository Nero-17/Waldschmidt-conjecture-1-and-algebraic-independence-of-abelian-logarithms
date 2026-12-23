import Q484.Tensor.PhysicalStepBudget
import Q484.Tensor.PhysicalNormBudget
import Q484.Upper.PhysicalCard

namespace Q484.Unnumbered20
open Q484.Tensor Q484.Upper
set_option maxHeartbeats 1800000

/-- The digit error at the specified numerator, before multiplying by the state count. -/
private theorem u29_digit_numerator (ρ b k U : ℕ) (hr : ρ ≤ 2^(2*U)) :
    assignedDigitError ρ b k ≤ (2:ℝ)^(k+2*U+3) / 2^b := by
  let x := (2:ℝ)^k
  let v := (2:ℝ)^(2*U)
  let e := 1/(2:ℝ)^b
  have hx : 1 ≤ x := one_le_pow₀ (by norm_num)
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  have he : e ≤ 1 := by
    unfold e
    rw [div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ (by norm_num)
  have hr' : (ρ:ℝ) ≤ v := by unfold v; exact_mod_cast hr
  have he0 : 0 ≤ e := by unfold e; positivity
  have hx0 := zero_le_one.trans hx
  have hv0 := zero_le_one.trans hv
  calc
    assignedDigitError ρ b k = (1 + ρ * (x + (x + e))) * e := by
      change e + ρ * (e*x + (x+e)*e) = _
      ring
    _ ≤ (x*v + v*(x+(x+x))) * e := by
      have h1 := one_le_mul_of_one_le_of_one_le hx hv
      have h2 := he.trans hx
      exact mul_le_mul_of_nonneg_right (add_le_add h1
        (mul_le_mul hr' (add_le_add le_rfl (add_le_add le_rfl h2))
          (by positivity) hv0)) he0
    _ = 4*x*v*e := by ring
    _ ≤ 8*x*v*e := by gcongr <;> norm_num
    _ = _ := by
      unfold x v e
      rw [pow_add _ (k+2*U) 3, pow_add _ k (2*U)]
      ring

/-- Local inputs to the untruncated trace estimate. The global trace power
and the growth of the outer weights are independent obligations. -/
theorem u29_rounding_operator_budget (State : Type) [Fintype State]
    (U s d ρ k : ℕ) (hU : 1024 ≤ U) (hs : s ≤ U) (hd : d ≤ 2^U)
    (hw : Fintype.card State + ρ ≤ 2^(2*U)) :
    let b : ℕ := 2^U
    let m := 2*k+5*U+6
    16*(k+5*U+10+(s+2)*(m+1)) ≤ b →
    let bits := b/2
    let prec := b/4
    let M₀ := (2:ℝ)^m
    let a := (2:ℝ)^(k+2*U+3)/2^b
    let δ := (2:ℝ)^(-(prec:ℝ)-5*U)
    0 ≤ M₀ ∧ 0 ≤ (prec:ℝ) ∧
    (Fintype.card State:ℝ)*((2:ℝ)^k+1/2^b) ≤ M₀ ∧
    (2:ℝ)^k+1/2^b ≤ M₀ ∧
    (Fintype.card State:ℝ) *
      (2^k + ρ * ((2:ℝ)^k * 2^k) + assignedDigitError ρ b k) ≤ M₀ ∧
    0 ≤ a ∧ 1/(2:ℝ)^b ≤ a ∧ assignedDigitError ρ b k ≤ a ∧
    (Fintype.card State:ℝ)*a ≤ (2:ℝ)^(-(bits:ℝ)) ∧
    a ≤ (2:ℝ)^(-(bits:ℝ)) ∧ 0 ≤ δ ∧
    ((s:ℝ)+2)*M₀^(s+1)*(2:ℝ)^(-(bits:ℝ)) ≤ δ ∧
    Real.sqrt (Fintype.card (Entry s d))*δ ≤ (2:ℝ)^(-(prec:ℝ)) := by
  intro b m growth bits prec M₀ a δ
  have hc : Fintype.card State ≤ 2^(2*U) := (Nat.le_add_right _ _).trans hw
  have hr : ρ ≤ 2^(2*U) := (Nat.le_add_left _ _).trans hw
  have hb : bits+k+2*(2*U)+6 ≤ b := by unfold bits; omega
  obtain ⟨left,right,step,_,_,_,wide,narrow⟩ := physicalStepBudget
    (Fintype.card State) (Fintype.card State) (fun _ : Unit => ρ)
    k b bits (2*U) hc hc (fun _ => hr) hb
  have hM : (2:ℝ)^(2*k+2*(2*U)+5) ≤ M₀ :=
    pow_le_pow_right₀ (by norm_num) (by unfold m; omega)
  have ha : a ≤ (2:ℝ)^(-((bits:ℝ)+((2*U:ℕ):ℝ))) := by
    rw [← Nat.cast_add,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      Real.rpow_natCast,← one_div]
    unfold a
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have he : 1/(2:ℝ)^b ≤ a :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  refine ⟨by unfold M₀; positivity,Nat.cast_nonneg _,left.trans hM,right.trans hM,
    (step ()).trans hM,by unfold a; positivity,he,u29_digit_numerator ρ b k U hr,
    (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans wide,ha.trans narrow,?_⟩
  let L := 3*U+1
  have hsize : s+2 ≤ 2^L := by
    have h := Nat.lt_two_pow_self (n := L)
    have hl : L = 3*U+1 := rfl
    omega
  obtain ⟨hδ,localBound,entry⟩ := physicalNormBudget s d k L (5*U) prec
    (physicalEntryCard hs hd) hsize
  have delta : δ = (2:ℝ)^(-((prec:ℝ)+((5*U:ℕ):ℝ))) := by
    unfold δ
    push_cast
    congr 1
    ring
  rw [delta]
  refine ⟨hδ,?_,entry⟩
  have hm : m ≤ 2*k+2*L+5 := by unfold m L; omega
  have hprod : (2*k+2*L+5)*(s+1) ≤ 2*((s+2)*(m+1)) := by
    rw [mul_comm (s+2),← mul_assoc]
    exact Nat.mul_le_mul (by unfold L m; omega) (by omega)
  have hbits : prec+5*U+L+(2*k+2*L+5)*(s+1) ≤ bits := by
    have hl : L = 3*U+1 := rfl
    unfold bits prec
    omega
  refine le_trans ?_ localBound
  have hm' : M₀ ≤ (2:ℝ)^(2*k+2*L+5) := pow_le_pow_right₀ (by norm_num) hm
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (neg_le_neg (show ((prec+5*U+L+(2*k+2*L+5)*(s+1) : ℕ) : ℝ) ≤ (bits : ℝ) from Nat.cast_le.mpr hbits))
  have hpos : 0 ≤ M₀ := by unfold M₀; positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hm' _) (by positivity))
    hpow (by positivity) (by positivity)

#print axioms u29_rounding_operator_budget
end Q484.Unnumbered20
