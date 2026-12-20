import Q484.Tensor.EnvelopeVal
import Q484.AddChange.IntegerCost
namespace Q484.Katz
open NumberField IsDedekindDomain Q484.AddChange Real
variable {F : Type} [Field F] [NumberField F]
noncomputable def entry77ILog (v : FinitePlace F) (n : ℕ) := Real.log ((v (n:F))⁻¹)

theorem entry77ILog_mul (v : FinitePlace F) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    entry77ILog v (a*b) = entry77ILog v a + entry77ILog v b := by
  have h₁ : v (a:F) ≠ 0 := (map_ne_zero v).mpr (Nat.cast_ne_zero.mpr ha.ne')
  have h₂ : v (b:F) ≠ 0 := (map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hb.ne')
  simp only [entry77ILog,Nat.cast_mul,map_mul,log_inv,log_mul h₁ h₂,neg_add]

theorem entry77ILog_integral (x : F) (n k : ℕ) (hn : 0 < n)
    (h : ∀ v : FinitePlace F, v x ≤ exp (k * entry77ILog v n)) :
    IsIntegral ℤ (((n^k:ℕ):F)*x) := by
  suffices ((n^k:ℕ):F)*x ∈ (algebraMap (𝓞 F) F).range by
    obtain ⟨a,ha⟩ := this
    rw [← ha]
    exact a.property
  apply HeightOneSpectrum.mem_integers_of_valuation_le_one
  intro p
  have hp := Q484.Tensor.envelopeVal_le p (((n^k:ℕ):F)*x) (fun _ => 0) (by
    intro v
    have hv : v (n:F) ≠ 0 := (map_ne_zero v).mpr (Nat.cast_ne_zero.mpr hn.ne')
    have hv' := lt_of_le_of_ne (NonnegHomClass.apply_nonneg v _) (Ne.symm hv)
    rw [Nat.cast_pow,map_mul,map_pow,Real.exp_zero]
    refine (mul_le_mul_of_nonneg_left (h v) (pow_nonneg hv'.le k)).trans ?_
    rw [entry77ILog,Real.exp_nat_mul,Real.exp_log (inv_pos.mpr hv'),← mul_pow,
      mul_inv_cancel₀ hv,one_pow])
  simpa using hp

theorem entry77ILog_cost (v : FinitePlace F) {A P T l m N : ℕ} (hA : 0 < A)
    (hP : 0 < P) (hT : 0 < T) (hl : 0 < l) (hm : 0 < m) (hn : 0 < N)
    (c : ℝ) (hc : 0 ≤ c) :
    let L := entry77ILog v
    let B := ((12+10*⌈c⌉₊:ℕ):ℝ) * L (A*P*T*l*m*N)
    L A + c * (3*(2*L (m*N)) + 2*L P + (L A + L N)) + L T ≤ B ∧
      4*(L l + 2*L (m*N)) ≤ B := by
  intro L B
  have pos (n : ℕ) : 0 ≤ L n := integerLog_nonneg n v
  have hn' : L (m*N) = L m + L N := entry77ILog_mul v hm hn
  have eq : L (A*P*T*l*m*N) = L A + L P + L T + L l + L m + L N := by
    unfold L
    rw [entry77ILog_mul v (by positivity) hn,entry77ILog_mul v (by positivity) hm,
      entry77ILog_mul v (by positivity) hl,entry77ILog_mul v (by positivity) hT,entry77ILog_mul v hA hP]
  unfold B
  rw [eq,hn']
  push_cast
  have hceil := Nat.le_ceil c
  have hsum := add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (pos A) (pos P)) (pos T)) (pos l)) (pos m)) (pos N)
  have hmul := mul_le_mul_of_nonneg_right hceil hsum
  have haux := mul_nonneg hc (show 0 ≤
      10*(L A + L P + L T + L l + L m + L N) -
      (3*(2*(L m + L N)) + 2*L P + (L A + L N)) by
        linarith [pos A,pos P,pos T,pos l,pos m,pos N])
  constructor <;> linarith [pos A,pos P,pos T,pos l,pos m,pos N,mul_nonneg hc hsum]
#print axioms entry77ILog_cost
#print axioms entry77ILog_integral
end Q484.Katz
