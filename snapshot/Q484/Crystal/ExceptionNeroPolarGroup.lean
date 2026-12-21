import Q484.Crystal.ExceptionNeroPolarExpand

namespace Q484.Crystal
open Polynomial
variable {K I Ω : Type} [Field K] [Fintype I] [Fintype Ω]

theorem exceptionNeroColumnCoeff (a b : K) (t k : ℕ) (hk : k ≤ t) :
    ((C a + C b * X)^t).coeff k = (t.choose k : K) * (a^(t-k) * b^k) := by
  rw [add_comm,add_pow,finsetSum_coeff,Finset.sum_eq_single k]
  · have h : (C b * X)^k * C a^(t-k) * (t.choose k : K[X]) =
        C ((t.choose k : K) * (a^(t-k) * b^k)) * X^k := by
      simp only [map_mul,map_pow,map_natCast,mul_pow]
      ring
    rw [h,coeff_C_mul,coeff_X_pow]
    simp
  · intro j _ ne
    have h : (C b * X)^j * C a^(t-j) * (t.choose j : K[X]) =
        C ((t.choose j : K) * (a^(t-j) * b^j)) * X^j := by
      simp only [map_mul,map_pow,map_natCast,mul_pow]
      ring
    rw [h,coeff_C_mul,coeff_X_pow]
    simp [ne,Ne.symm ne]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim

open Classical in
theorem exceptionNeroPolarGroup (t k : Ω → I → ℕ) (hk : ∀ ω i, k ω i ≤ t ω i)
    (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K) (c : Ω → K) :
    neroPolarFunction t k ℓ c =
      ∑ a ∈ Finset.univ.image (fun ω => (t ω,k ω)),
        (∏ i, ((a.1 i).choose (a.2 i) : K)) •
        (fun g : I → NeroSL K =>
          ∑ ω, (if t ω = a.1 ∧ k ω = a.2 then c ω else 0) *
            ∏ i, (ℓ ω i (fun r => (g i).val r 0))^(a.1 i-a.2 i) *
              (ℓ ω i (fun r => (g i).val r 1))^(a.2 i)) := by
  funext g
  simp only [neroPolarFunction,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ.image (fun ω => (t ω,k ω)))]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (t ω,k ω)]
  · simp only [and_self,if_true,exceptionNeroColumnCoeff _ _ _ _ (hk ω _),Finset.prod_mul_distrib]
    ring
  · rintro ⟨d,j⟩ _ ne
    have h : ¬ (t ω = d ∧ k ω = j) := fun p => ne (Prod.ext p.1.symm p.2.symm)
    simp [h]
  · exact fun h => (h (Finset.mem_image_of_mem _ (Finset.mem_univ ω))).elim

#print axioms exceptionNeroPolarGroup
end Q484.Crystal
