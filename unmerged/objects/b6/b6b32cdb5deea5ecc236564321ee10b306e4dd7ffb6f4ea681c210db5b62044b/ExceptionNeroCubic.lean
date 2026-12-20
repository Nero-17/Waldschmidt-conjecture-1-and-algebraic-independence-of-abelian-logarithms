import Q484.Crystal.ExceptionNeroBinary
import Q484.Crystal.ExceptionNeroSwapDet

namespace Q484.Crystal
variable {I K : Type} [Fintype I] [DecidableEq I] [Field K] [CharZero K]

def neroCubicRemainders (v : I → Fin 2 → K) :
    Set ({M : Matrix (Fin 2) (Fin 2) K // M.det = 1} → K) :=
  {f | ∃ (s : Finset I) (p : I → Fin 2), s.card + 2 = Fintype.card I ∧
    f = fun g => ∏ k ∈ s, g.val.mulVec (v k) (p k)}

theorem exceptionNeroCubic (v : I → Fin 2 → K) (c : (I → Fin 2) → K)
    (h : ∀ z : K, (∑ p : I → Fin 2, z ^ neroBinaryWeight p * c p) = 0) :
    (fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
      ∑ p, c p * ∏ i, g.val.mulVec (v i) (p i)) ∈
      Submodule.span K (neroCubicRemainders v) := by
  let S := Submodule.span K (neroCubicRemainders v)
  let x := fun (p : I → Fin 2) (g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1}) =>
    ∏ i, g.val.mulVec (v i) (p i)
  have hs (p : I → Fin 2) (i j : I) : x (p ∘ Equiv.swap i j) - x p ∈ S := by
    by_cases hij : i = j
    · subst j
      simp
    let s := (Finset.univ.erase i).erase j
    have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have card : s.card + 2 = Fintype.card I := by
      have h₁ := Finset.card_erase_add_one hj
      have h₂ := Finset.card_erase_add_one (Finset.mem_univ i)
      rw [Finset.card_univ] at h₂
      unfold s
      omega
    let r := fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
      ∏ k ∈ s, g.val.mulVec (v k) (p k)
    have hr : r ∈ S := Submodule.subset_span ⟨s,p,card,rfl⟩
    have e : x p - x (p ∘ Equiv.swap i j) =
        (v i (p i) * v j (p j) - v i (p j) * v j (p i)) • r := by
      funext g
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact exceptionNeroSwapSL g.val g.property v p i j hij
    rw [← neg_sub, e]
    exact S.neg_mem (S.smul_mem _ hr)
  have eq : (fun g : {M : Matrix (Fin 2) (Fin 2) K // M.det = 1} =>
      ∑ p, c p * ∏ i, g.val.mulVec (v i) (p i)) = ∑ p, c p • x p := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, x]
  rw [eq]
  exact exceptionNeroForward S x hs c h

#print axioms exceptionNeroCubic
end Q484.Crystal

