import Mathlib
namespace Q484.Height

theorem u13_independent {E I : Type*} [AddCommGroup E] [Fintype I]
    (P : I → E) (n : ℕ) (hn : 0 < n)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 →
      m • (∑ i, a i • P i) = 0 → a = 0) :
    (∀ (a : I → ℤ) (m : ℤ), m ≠ 0 →
      m • (∑ i, a i • (n • P i)) = 0 → a = 0) ∧
    (∀ i, n • P i ≠ 0) ∧ (∀ i j, n • P i + n • P j ≠ 0) := by
  classical
  have h (a : I → ℤ) (m : ℤ) (hm : m ≠ 0)
      (he : m • (∑ i, a i • (n • P i)) = 0) : a = 0 := by
    apply hi a (m * (n : ℤ)) (mul_ne_zero hm (by exact_mod_cast hn.ne'))
    rw [mul_smul, natCast_zsmul, Finset.smul_sum]
    simpa only [show ∀ i, n • (a i • P i) = a i • (n • P i) from
      fun i => smul_comm n (a i) (P i)] using he
  let d : I → I → ℤ := fun i k => if k = i then 1 else 0
  have hd (i : I) : (∑ k, d i k • (n • P k)) = n • P i := by
    simp [d, ite_smul]
  refine ⟨h,?_,?_⟩
  · intro i he
    have hz := h (d i) 1 one_ne_zero (by rw [one_smul, hd, he])
    simpa [d] using congrFun hz i
  · intro i j he
    have hz := h (d i + d j) 1 one_ne_zero (by
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib,hd,one_smul,he])
    by_cases hij : i = j
    · subst j
      have hh := congrFun hz i
      norm_num [d] at hh
    · simpa [d,hij] using congrFun hz i
end Q484.Height
