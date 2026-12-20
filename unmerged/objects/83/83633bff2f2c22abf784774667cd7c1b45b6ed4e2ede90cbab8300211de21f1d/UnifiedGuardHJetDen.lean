import Q484.HeightGrid.HJet
import Q484.Smooth.Principal
namespace Q484.HeightGrid
open Q484.Smooth NumberField
open scoped NumberField Classical
variable {K : Type} [NormedField K]
theorem HJet.guardIntegral {x y b : ℕ → K} {g : K} (h : HJet x y b g)
    (S : Subring K) (a : K) (ha : a ∈ S) (hx : a*x 0 ∈ S)
    (hy : a^2*y 0 ∈ S) (hb : a*b 0 ∈ S) (hg : a^3*(g/2) ∈ S) (n : ℕ) :
    a^(n+1)*x n ∈ S ∧ a^(n+2)*y n ∈ S ∧ a^(n+1)*b n ∈ S := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa using And.intro hx (And.intro hy hb)
    | succ n =>
      rw [h.dx,h.dy,h.db]
      refine ⟨(ih n (by omega)).2.1,?_,?_⟩
      · rw [mul_sub]
        apply S.sub_mem
        · rw [mul_left_comm,Finset.mul_sum]
          apply S.mul_mem (by norm_num)
          apply S.sum_mem
          intro i hi
          have hi' := Finset.mem_range.mp hi
          rw [mul_left_comm]
          apply S.mul_mem (S.natCast_mem _)
          have h₁ := (ih i hi').1
          have h₂ := (ih (n-i) (by omega)).1
          have eq : a^(n+1+2)*(x i*x (n-i)) =
              a * ((a^(i+1)*x i)*(a^(n-i+1)*x (n-i))) := by
            rw [show n+1+2 = 1+((i+1)+(n-i+1)) by omega,pow_add,pow_one,pow_add a (i+1)]
            ac_rfl
          rw [eq]
          exact S.mul_mem ha (S.mul_mem h₁ h₂)
        · split
          · subst n; exact hg
          · simp
      · rw [show n+1+1 = (n+1)+1 by rfl,pow_succ a (n+1),mul_right_comm]
        exact S.mul_mem (ih n (by omega)).1 ha

theorem guardRaiseIntegral [NumberField K] {a n m : ℕ} (x : K)
    (hx : (a:K)^n*x ∈ (integralClosure ℤ K).toSubring) (h : n ≤ m) :
    IdealClears (Ideal.span {((a^m:ℕ):𝓞 K)}) x := by
  apply idealClears_natCast
  rw [Nat.cast_pow,← Nat.sub_add_cancel h,pow_add,mul_assoc]
  exact (integralClosure ℤ K).toSubring.mul_mem
    ((integralClosure ℤ K).toSubring.pow_mem ((integralClosure ℤ K).toSubring.natCast_mem _) _) hx
#print axioms HJet.guardIntegral
end Q484.HeightGrid
