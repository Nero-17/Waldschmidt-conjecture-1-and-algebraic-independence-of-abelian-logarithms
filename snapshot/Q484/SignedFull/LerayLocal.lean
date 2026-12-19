import Mathlib

namespace Q484.Signed

variable (p : ℕ) [Fact p.Prime] {M : Type*} [AddCommGroup M] [Module ℤ_[p] M]

theorem leray_divisible_zero [Module.Finite ℤ_[p] M]
    (x : ℕ → M) (step : ∀ n, x n = p • x (n+1)) : ∀ n, x n = 0 := by
  intro n
  let I := IsLocalRing.maximalIdeal ℤ_[p]
  have hi : I ≠ ⊤ := Ideal.IsMaximal.ne_top inferInstance
  rw [← Submodule.mem_bot (R := ℤ_[p]),
    ← Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hi, Submodule.mem_iInf]
  intro k
  have h : x n = (p : ℤ_[p]) ^ k • x (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        x n = (p : ℤ_[p]) ^ k • x (n+k) := ih
        _ = _ := by
          rw [step (n+k),pow_succ,mul_smul,Nat.cast_smul_eq_nsmul,Nat.add_assoc]
  rw [h]
  apply Submodule.smul_mem_smul _ Submodule.mem_top
  apply Ideal.pow_mem_pow
  rw [show I = _ from PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.subset_span (Set.mem_singleton _)

theorem leray_fixed_pow (F : Module.End ℤ_[p] M) (x : M) (h : F x = x) (j : ℕ) :
    (F ^ j) x = x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pow_succ, Module.End.mul_apply,h,ih]

theorem leray_norm_zero [Module.Finite ℤ_[p] M]
    (F : ℕ → Module.End ℤ_[p] M) (next : ∀ n, F (n+1) = (F n)^p)
    (x : ℕ → M) (fixed : ∀ n, F n (x n) = x n)
    (norm : ∀ n, x n = ∑ j ∈ Finset.range p, (F n ^ j) (x (n+1))) :
    ∀ n, x n = 0 := by
  let S := fun n => LinearMap.ker (F n - LinearMap.id)
  have mem (n : ℕ) (y : M) : y ∈ S n ↔ F n y = y := by
    simp only [S, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    intro n y hy
    rw [mem,next]
    exact leray_fixed_pow p _ _ ((mem n y).mp hy) p
  obtain ⟨_,⟨N,rfl⟩,maximal⟩ := (wellFounded_gt (α := Submodule ℤ_[p] M)).has_min
    (Set.range S) (Set.range_nonempty S)
  have step (n : ℕ) : x (N+n) = p • x (N+(n+1)) := by
    have eq : S (N+n) = S (N+n+1) :=
      (mono (Nat.le_succ _)).eq_of_not_lt (fun h =>
        maximal _ (Set.mem_range_self (N+n+1)) ((mono (Nat.le_add_right N n)).trans_lt h))
    have h : F (N+n) (x (N+n+1)) = x (N+n+1) := by
      rw [← mem,eq,mem]
      exact fixed _
    rw [norm (N+n)]
    simp only [leray_fixed_pow p _ _ h,Finset.sum_const,Finset.card_range]
    rw [Nat.add_assoc]
  have tail := leray_divisible_zero p (fun k => x (N+k)) step
  intro n
  have down (k : ℕ) : x (n+k) = 0 → x n = 0 := by
    induction k with
    | zero => exact id
    | succ k ih =>
      intro h
      apply ih
      rw [norm (n+k)]
      simp [show x (n+k+1) = 0 from h]
  exact down N (by rw [Nat.add_comm]; exact tail n)

end Q484.Signed
