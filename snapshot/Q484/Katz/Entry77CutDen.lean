import Q484.Katz.Entry77CutClear
import Q484.CrystalFull.JetHeightField
import Q484.CrystalFull.JetHeightLog
namespace Q484.Katz
open PowerSeries NumberField Q484.CrystalFull
set_option maxHeartbeats 2000000
variable {F K : Type*} [Field F] [NumberField F] [NormedField K] [CharZero K]

private theorem cutCoeff (p : Polynomial K) (n : ℕ) :
    coeff n (Polynomial.aeval (X : PowerSeries K) p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
    change coeff n (C a * X^m) = _
    by_cases e : m = n <;> simp [coeff_C_mul,coeff_X_pow,Polynomial.coeff_C_mul,e,Ne.symm]

private theorem cutRaise (S : Subring K) (x : K) {m n : ℕ} (h : m ∣ n)
    (hx : (m:K)*x ∈ S) : (n:K)*x ∈ S := by
  obtain ⟨b,rfl⟩ := h
  rw [Nat.cast_mul,mul_comm (m:K),mul_assoc]
  exact S.mul_mem (jet_nat_mem S _) hx

theorem entry77CutDenAux (S : Subring K) (d : ℕ)
    (L P : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (Q : PowerSeries K)
    (hL : L.map constantCoeff = 1) (hQ : coeff 0 Q = 0)
    (hd : ∀ m, (d:K)*coeff m Q ∈ S)
    (hp : ∀ i l m, (d:K)*coeff m (P i l) ∈ S)
    (ode : ∀ i j, derivative (L i j) =
      (∑ l, P i l * L l j) + Q * derivative (L i j)) (n : ℕ) (i j : Fin 2) :
    ((n.factorial*d^n : ℕ):K)*coeff n (L i j) ∈ S := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    cases n with
    | zero =>
      have e : constantCoeff (L i j) = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) hL
      simp only [coeff_zero_eq_constantCoeff,e,Matrix.one_apply,Nat.factorial_zero,pow_zero,
        mul_one,Nat.cast_one,one_mul]
      split <;> simp
    | succ n =>
      have step (m : ℕ) (hm : m ≤ n) (l : Fin 2) (z : K) (hz : (d:K)*z ∈ S) :
          ((n.factorial*d^(n+1) : ℕ):K)*(z*coeff m (L l j)) ∈ S := by
        have hh := cutRaise S _ (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hm)
          (pow_dvd_pow d hm)) (ih m (by omega) l j)
        rw [pow_succ,← mul_assoc n.factorial,Nat.cast_mul]
        rw [show ((n.factorial*d^n:ℕ):K) * d * (z * coeff m (L l j)) =
          (d*z)*(((n.factorial*d^n:ℕ):K)*coeff m (L l j)) by ring]
        exact S.mul_mem hz hh
      have eq := congrArg (coeff n) (ode i j)
      rw [coeff_derivative,map_add,map_sum,coeff_mul] at eq
      rw [Nat.factorial_succ,mul_assoc (n+1),Nat.cast_mul,Nat.cast_succ,
        mul_comm ((n:K)+1),mul_assoc,mul_comm ((n:K)+1),eq,mul_add,Finset.mul_sum,Finset.mul_sum]
      apply S.add_mem
      · apply S.sum_mem
        intro l _
        rw [coeff_mul,Finset.mul_sum]
        apply S.sum_mem
        intro t ht
        have he : t.1+t.2=n := by simpa using ht
        exact step t.2 (by omega) l _ (hp i l t.1)
      · apply S.sum_mem
        intro t ht
        have he : t.1+t.2=n := by simpa using ht
        by_cases h : t.1 = 0
        · simp [h,hQ]
        rw [coeff_derivative,← mul_assoc (coeff t.1 Q),← mul_assoc]
        exact S.mul_mem (step (t.2+1) (by omega) i _ (hd t.1))
          (S.add_mem (jet_nat_mem S _) S.one_mem)

#print axioms entry77CutDenAux
variable {σ : Type*} [IsUltrametricDist K] {φ : F →+* K} {A B : Polynomial F}
  {h : (A^3-27*B^2).eval 0 ≠ 0} {u : F}

theorem entry77CutDen (a : JetFrameData σ K (φ u))
    (ode : let r := jetStandardBase (σ:=σ) φ A B h
           a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ,
      let den := d^n * (n.factorial*d^n*1)
      0 < den ∧ Real.log den ≤ n * Real.log ((n:ℝ)+2) +
        (Real.log d + Real.log d) * ((n:ℝ)+n) ∧
      ∀ i j, ∃ z : F, φ z = entry77Cut a.L (φ u) n i j ∧
        IsIntegral ℤ ((den:F)*z) ∧ ∀ v : FinitePlace F, v ((den:F)*z) ≤ 1 := by
  classical
  obtain ⟨Δ,P,hΔ,hP⟩ := entry77CutClear (A:=A) (B:=B) (h:=h) a ode
  let T : Option (Fin 2 × Fin 2) → Polynomial F
    | none => 1-Δ
    | some ij => P ij.1 ij.2
  obtain ⟨d,hd,clear⟩ := jetField_clear (K := F)
    (fun t : Option (Σ b, ↥(T b).support) =>
      t.elim u (fun w => (T w.1).coeff w.2.val))
  let S := (integralClosure ℤ F).toSubring.map φ
  have mem (b) (m : ℕ) : (d:K)*coeff m (Polynomial.aeval (X : PowerSeries K)
      ((T b).map φ)) ∈ S := by
    rw [cutCoeff,Polynomial.coeff_map]
    by_cases hm : m ∈ (T b).support
    · exact ⟨_,clear (some ⟨b,⟨m,hm⟩⟩),by simp [map_mul]⟩
    · rw [Polynomial.notMem_support_iff.mp hm,map_zero,mul_zero]
      exact S.zero_mem
  let Q := Polynomial.aeval (X : PowerSeries K) ((T none).map φ)
  have hQ : coeff 0 Q = 0 := by
    rw [coeff_zero_eq_constantCoeff,jetSeries_aeval_zero]
    rw [← map_zero φ,Polynomial.eval_map_apply]
    simp [T,hΔ]
  have hu : (d:K)*φ u ∈ S := ⟨_,clear none,by simp [map_mul]⟩
  refine ⟨d,hd,fun n => ?_⟩
  dsimp only
  refine ⟨by positivity,by simpa using jetHeight_log_den d d 1 n n hd hd one_pos,?_⟩
  intro i j
  obtain ⟨z,hz⟩ := entry77CutField (A:=A) (B:=B) (h:=h) a ode n i j
  have integral : φ (((d^n * (n.factorial*d^n*1) : ℕ):F)*z) ∈ S := by
    rw [map_mul,map_natCast,hz,entry77Cut,Finset.mul_sum]
    apply S.sum_mem
    intro m hm
    have hmn := (Finset.mem_range.mp hm).le
    have aux := entry77CutDenAux S d a.L
      (fun i j => Polynomial.aeval (X : PowerSeries K) ((P i j).map φ)) Q a.init hQ
      (mem none) (fun i j => mem (some (i,j))) (by
        intro b k
        rw [← hP b k]
        simp only [Q,T,Polynomial.map_sub,Polynomial.map_one,map_sub,map_one]
        ring) m i j
    have h1 := cutRaise S _ (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hmn)
      (pow_dvd_pow d hmn)) aux
    have h2 := S.pow_mem hu m
    rw [mul_pow,← Nat.cast_pow] at h2
    have h3 := cutRaise S _ (pow_dvd_pow d hmn) h2
    rw [mul_one,Nat.cast_mul]
    convert S.mul_mem h3 h1 using 1
    ring
  obtain ⟨x,hx,he⟩ := integral
  have hi : IsIntegral ℤ (((d^n * (n.factorial*d^n*1) : ℕ):F)*z) := by
    rw [← φ.injective he]
    exact hx
  refine ⟨z,hz,hi,fun v => ?_⟩
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F v.maximalIdeal (⟨_,hi⟩ : 𝓞 F)

#print axioms entry77CutDen
end Q484.Katz
