import Q484.Crystal.ExceptionFourLeakList
import Q484.Crystal.ExceptionFourLeakPure

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {I K : Type} [Field K] [CharZero K] [Fintype I] [DecidableEq I]

theorem fourLeakDiff_pure (l : List (I × Fin 2)) (t : I → ℕ) (le : fourLeakCount l ≤ t) :
    ∃ c : K, c ≠ 0 ∧ ∀ a : I × Fin 2 → K,
      fourLeakDiff l (fourLeakPure t a) =
        (c * (l.map a).prod) • fourLeakPure (t - fourLeakCount l) a := by
  induction l with
  | nil => exact ⟨1,one_ne_zero,fun a => by simp [fourLeakDiff,fourLeakCount]⟩
  | cons z l ih =>
    have sub : fourLeakCount l ≤ t := fun i =>
      le_trans (Nat.le_add_right _ _) (le i)
    obtain ⟨c,nz,hc⟩ := ih sub
    let r := t - fourLeakCount (z::l)
    have e : t - fourLeakCount l = fourEulerUp r z.1 := by
      funext k
      have hk := le k
      simp only [r,Pi.sub_apply,fourLeakCount,fourEulerUp] at hk ⊢
      omega
    have hs : ((r z.1 + 1 : ℕ) : K) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (r z.1)
    refine ⟨c * ((r z.1 + 1 : ℕ) : K), mul_ne_zero nz hs, ?_⟩
    intro a
    change pderiv z (fourLeakDiff l (fourLeakPure t a)) =
      (c * ((r z.1 + 1 : ℕ) : K) * (a z * (l.map a).prod)) • fourLeakPure r a
    have sm (u : K) (v : MvPolynomial (I × Fin 2) K) :
        pderiv z (u • v) = u • pderiv z v := (pderiv z).toLinearMap.map_smul u v
    rw [hc, e, sm, fourLeakPure_step r a z.1 z.2, smul_smul]
    congr 1
    ring

#print axioms fourLeakDiff_pure
end
end Q484.Crystal
