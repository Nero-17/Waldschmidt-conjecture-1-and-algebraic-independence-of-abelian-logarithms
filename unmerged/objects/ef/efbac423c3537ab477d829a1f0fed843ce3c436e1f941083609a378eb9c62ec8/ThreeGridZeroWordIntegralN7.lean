import Q484.MixedSlots.ThreeGridZeroTaylorIntegralN7
namespace Q484.MixedSlots
open Q484.Smooth Q484.Arch Q484.ChartPhysical Q484.Readout Q484.PositiveSection MvPolynomial
open Q484.CrystalFull Q484.Height
open scoped Classical
set_option maxHeartbeats 3000000

theorem threeGridZeroWordIntegralN7 {I L : Type} [Field L] [CharZero L] [Fintype I]
    {d : ℕ} (W : Fin d → I → MvPolynomial I L) (q : MvPolynomial I L)
    (s b J : ℕ)
    (hw : ∀ i j, C (s:L)*W i j ∈ jetIntegral I (integralClosure ℤ L).toSubring)
    (hq : C (b:L)*q ∈ jetIntegral I (integralClosure ℤ L).toSubring)
    (a : Fin d → ℕ) (ha : (∑ i, a i) ≤ J) (n : I →₀ ℕ) :
    IsIntegral ℤ (((J.factorial*s^J*b:ℕ):L) *
      (nodeDerivativePolynomial (zeroWordD W) q a).coeff n) := by
  let A := (integralClosure ℤ L).toSubring
  have word (k : ℕ) (u : Fin k → Fin d) :
      C ((s:L)^k*b) * wordDeriv (fun i => zeroWordD W i) u q ∈ jetIntegral I A := by
    induction k with
    | zero => simpa [wordDeriv] using hq
    | succ k ih =>
      have hi := jetIntegral_deriv A (zeroWordD W (u (Fin.last k))) (s:L)
        (fun j => by rw [taylorWordX]; exact hw _ j) _ (ih (Fin.init u))
      have hz : zeroWordD W (u (Fin.last k)) (C ((s:L)^k*b)) = 0 :=
        (zeroWordD W (u (Fin.last k))).map_algebraMap _
      rw [Derivation.leibniz,hz,smul_zero,add_zero,smul_eq_mul] at hi
      rw [← Fin.snoc_init_self u,wordDeriv_snoc,pow_succ',mul_assoc,map_mul C (s:L),mul_assoc]
      exact hi
  suffices h : C (((J.factorial*s^J*b:ℕ):L)) * nodeDerivativePolynomial (zeroWordD W) q a ∈
      jetIntegral I A by
    have hn := h n
    rw [coeff_C_mul] at hn
    exact hn
  rw [nodeDerivativePolynomial,wordCoefficient,Finset.mul_sum]
  apply (jetIntegral I A).sum_mem
  intro u _
  split
  · let k := ∑ i, a i
    obtain ⟨r,hr⟩ := Nat.factorial_dvd_factorial ha
    have hf : (J.factorial:L) = (k.factorial:L)*r := by exact_mod_cast hr
    have nz : (k.factorial:L) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have e : ((J.factorial*s^J*b:ℕ):L) * (k.factorial:L)⁻¹ =
        ((r:L)*s^(J-k))*((s:L)^k*b) := by
      push_cast
      rw [hf,show (s:L)^J = (s:L)^(J-k)*(s:L)^k by rw [← pow_add,Nat.sub_add_cancel ha]]
      field_simp
      <;> ring
    rw [← mul_assoc,← map_mul,e,map_mul C ((r:L)*s^(J-k)),mul_assoc]
    exact (jetIntegral I A).mul_mem
      (jetIntegral_C A (A.mul_mem (jet_nat_mem A r) (A.pow_mem (jet_nat_mem A s) _)))
      (word k u)
  · rw [mul_zero]; exact (jetIntegral I A).zero_mem

theorem threeGridZeroRawFromFieldN7 {K L Ω ι V : Type}
    [Field K] [NumberField K] [Field L] [CharZero L] [Algebra L K]
    [Fintype ι] [Fintype V] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) (s b : ℕ)
    (hw : ∀ i j, C (s:L)*threeGridManyFieldN6 r₁ r₂ g₂ i j ∈
      jetIntegral _ (integralClosure ℤ L).toSubring)
    (hq : ∀ t, C (b:L)*q t ∈ jetIntegral _ (integralClosure ℤ L).toSubring) :
    ∀ t, C ((J.factorial*s^J*b:ℕ):K) * threeGridZeroRawF J r₁ r₂ g₂ q t ∈
      jetIntegral _ (integralClosure ℤ K).toSubring := by
  apply threeGridZeroTaylorIntegralN7 J r₁ r₂ g₂ q (J.factorial*s^J*b)
  intro t a n
  refine threeGridZeroWordIntegralN7 (threeGridField (threeGridManyFieldN6 r₁ r₂ g₂)) (q t) s b J ?_ (hq t) a.val (Nat.le_of_lt_succ a.property) n
  intro i j
  cases j with
  | inl j => simp [threeGridField]
  | inr j => exact hw i j

#print axioms threeGridZeroRawFromFieldN7
end Q484.MixedSlots
