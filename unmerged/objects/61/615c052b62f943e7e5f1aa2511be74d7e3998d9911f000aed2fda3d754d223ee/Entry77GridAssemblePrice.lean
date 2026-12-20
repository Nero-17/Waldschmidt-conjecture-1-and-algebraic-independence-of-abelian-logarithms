import Q484.Katz.Entry77GridScalarX
import Q484.Katz.Entry77GridAssemble
namespace Q484.Katz
open Q484.Height.MarkedProjection
noncomputable section
variable {d n : ℕ} [NeZero n] {M : Type} [Field M] [CharZero M]
local notation "G" => Multiplicative (Fin (d+1) → ZMod n)
set_option maxHeartbeats 2000000

def entry77GridCommonBound (A : Option Unit → ℝ) (n : ℕ) : ℕ :=
  ⌈Real.exp ((A none + A (some ()))*(1+Real.log n))⌉₊

def entry77GridCommonDen (den k : Option Unit → ℕ) (n : ℕ) : ℕ :=
  n*(den none*n)^k none*(den (some ())*n)^k (some ())

theorem entry77GridAssemblePrice (B W W' : G → Entry77Axes → M)
    (A : Option Unit → ℝ) (den k : Option Unit → ℕ)
    (hA : ∀ i, 0 ≤ A i) (hd : ∀ i, 0 < den i)
    (arch : ∀ (σ : M →+* ℂ) x i,
      ‖σ (B x i)‖ ≤ Real.exp (A i.1*(1+Real.log n)) ∧
      ‖σ (W x i)‖ ≤ Real.exp (A i.1*(1+Real.log n)) ∧
      ‖σ (W' x i)‖ ≤ Real.exp (A i.1*(1+Real.log n)))
    (integ : ∀ x i, IsIntegral ℤ ((((den i.1*n)^k i.1 : ℕ):M)*B x i) ∧
      IsIntegral ℤ ((((den i.1*n)^k i.1 : ℕ):M)*W x i) ∧
      IsIntegral ℤ ((((den i.1*n)^k i.1 : ℕ):M)*W' x i)) :
    let B' := entry77GridCommonBound A n
    let z := entry77GridCommonDen den k n
    let w := entry77GridAssembleValues (entry77GridScalarX M) B W W'
    1 ≤ B' ∧ 0 < z ∧
    (∀ (σ : M →+* ℂ) y, ‖σ (w y).X‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).W i)‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).W' i)‖ ≤ (B':ℝ)) ∧
    (∀ (σ : M →+* ℂ) y i, ‖σ ((w y).B i)‖ ≤ (B':ℝ)) ∧
    (∀ y, IsIntegral ℤ ((z:M)*(w y).X)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).W i)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).W' i)) ∧
    (∀ y i, IsIntegral ℤ ((z:M)*(w y).B i)) := by
  intro B' z w
  have hn := NeZero.pos n
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  have hB : 1 ≤ B' := Nat.ceil_pos.mpr (Real.exp_pos _)
  have hz : 0 < z := by
    have h₀ := hd none
    have h₁ := hd (some ())
    unfold z entry77GridCommonDen
    positivity
  have bound (j : Option Unit) : Real.exp (A j*(1+Real.log n)) ≤ (B':ℝ) := by
    apply le_trans _ (Nat.le_ceil _)
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rcases j with _|⟨⟩
    · exact le_add_of_nonneg_right (hA _)
    · exact le_add_of_nonneg_left (hA _)
  have integral (j : Option Unit) (v : M) (hv : IsIntegral ℤ ((((den j*n)^k j : ℕ):M)*v)) :
      IsIntegral ℤ ((z:M)*v) := by
    have dvd : (den j*n)^k j ∣ z := by
      unfold z entry77GridCommonDen
      rcases j with _|⟨⟩
      · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
      · exact dvd_mul_left _ _
    obtain ⟨a,ha⟩ := dvd
    rw [ha,Nat.cast_mul,mul_comm _ (a:M),mul_assoc]
    exact (isIntegral_natCast (R:=ℤ) a).mul hv
  exact ⟨hB,hz,fun σ x => (entry77GridScalarX_bound σ x).trans (by exact_mod_cast hB),
    fun σ x i => (arch σ x i).2.1.trans (bound i.1),
    fun σ x i => (arch σ x i).2.2.trans (bound i.1),
    fun σ x i => (arch σ x i).1.trans (bound i.1),
    fun x => entry77GridScalarX_integral x z (dvd_mul_of_dvd_left (dvd_mul_right _ _) _),
    fun x i => integral i.1 _ (integ x i).2.1,fun x i => integral i.1 _ (integ x i).2.2,
    fun x i => integral i.1 _ (integ x i).1⟩
#print axioms entry77GridAssemblePrice
end
end Q484.Katz
