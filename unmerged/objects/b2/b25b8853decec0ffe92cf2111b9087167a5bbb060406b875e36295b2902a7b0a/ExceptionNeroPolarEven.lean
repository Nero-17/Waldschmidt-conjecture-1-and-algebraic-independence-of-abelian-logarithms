import Q484.Crystal.ExceptionNeroDense

namespace Q484.Crystal
open MvPolynomial Finset
open scoped Classical
variable {I : Type} [Fintype I]
noncomputable section
private def polarFlip (x : NeroSL ℂ) (b : Fin 2) : NeroSL ℂ :=
  if b = 0 then x else ⟨-x.val,by rw [Matrix.det_neg, Fintype.card_fin, x.property]; norm_num⟩

private def polarMonos (I : Type) [Fintype I] : Submodule ℂ ((I → NeroSL ℂ) → ℂ) :=
  Submodule.span ℂ {f : (I → NeroSL ℂ) → ℂ | ∃ (n : I → ℕ) (a b : ∀ i, Fin (n i) → Fin 2),
    (∀ i, Even (n i)) ∧ f = fun g => ∏ i, ∏ j, (g i).val (a i j) (b i j)}

private theorem polarMonoSum (f : I → NeroSL ℂ → ℂ)
    (hf : ∀ i, ∃ (n : ℕ) (a b : Fin n → Fin 2), ∀ x : NeroSL ℂ,
      f i x = ∏ j, x.val (a j) (b j)) :
    (fun g : I → NeroSL ℂ => ∑ ε : I → Fin 2, ∏ i, f i (polarFlip (g i) (ε i))) ∈
      polarMonos I := by
  classical
  choose n a b h using hf
  have eq : (fun g : I → NeroSL ℂ => ∑ ε : I → Fin 2, ∏ i, f i (polarFlip (g i) (ε i))) =
      (∏ i, (1 + (-1 : ℂ) ^ n i)) • (fun g : I → NeroSL ℂ => ∏ i, f i (g i)) := by
    funext g
    rw [← Fintype.prod_sum (fun i r => f i (polarFlip (g i) r)), Pi.smul_apply,
      smul_eq_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    simp [polarFlip,h,Finset.prod_neg,add_mul]
  rw [eq]
  by_cases he : ∀ i, Even (n i)
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨n,a,b,he,by funext g; simp only [h]⟩
  · obtain ⟨i,hi⟩ := not_forall.mp he
    have odd := Nat.not_even_iff_odd.mp hi
    rw [Finset.prod_eq_zero (mem_univ i) (by rw [odd.neg_one_pow]; simp),zero_smul]
    exact Submodule.zero_mem _

private theorem polarSumEval (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (f : I → NeroSL ℂ → ℂ)
    (hf : ∀ i, ∃ (n : ℕ) (a b : Fin n → Fin 2), ∀ x : NeroSL ℂ,
      f i x = ∏ j, x.val (a j) (b j)) :
    (fun g : I → NeroSL ℂ => ∑ ε : I → Fin 2,
      eval (neroCoordinates (fun i => polarFlip (g i) (ε i))) Q *
        ∏ i, f i (polarFlip (g i) (ε i))) ∈ polarMonos I := by
  classical
  induction Q using MvPolynomial.induction_on generalizing f with
  | C c =>
    simp only [eval_C, ← Finset.mul_sum]
    exact Submodule.smul_mem _ c (polarMonoSum f hf)
  | add P Q hp hq =>
    simp only [map_add,add_mul,Finset.sum_add_distrib]
    exact Submodule.add_mem _ (hp f hf) (hq f hf)
  | mul_X P t hp =>
    rcases t with ⟨i,r,s⟩
    let z (j : I) (x : NeroSL ℂ) := (if j = i then x.val r s else 1) * f j x
    have hz : ∀ j, ∃ (n : ℕ) (a b : Fin n → Fin 2), ∀ x : NeroSL ℂ,
        z j x = ∏ k, x.val (a k) (b k) := by
      intro j
      obtain ⟨n,a,b,hab⟩ := hf j
      by_cases hj : j = i
      · refine ⟨n+1,Fin.cons r a,Fin.cons s b,?_⟩
        intro x
        rw [Fin.prod_univ_succ]
        subst j
        simp [z,hab]
      · exact ⟨n,a,b,fun x => by simp [z,hj,hab]⟩
    have prod (x : I → NeroSL ℂ) : (∏ j, z j (x j)) =
        (x i).val r s * ∏ j, f j (x j) := by
      simp only [z,Finset.prod_mul_distrib]
      simp
    have he (x : I → NeroSL ℂ) :
        eval (neroCoordinates x) (P * X (i,r,s)) * (∏ j, f j (x j)) =
        eval (neroCoordinates x) P * ∏ j, z j (x j) := by
      rw [map_mul,eval_X,prod,mul_assoc]
      rfl
    simp_rw [he]
    exact hp z hz

theorem exceptionNeroPolarEven (Q : MvPolynomial (I × Fin 2 × Fin 2) ℂ)
    (F : (I → NeroSL ℂ) → ℂ) (hQ : ∀ g, F g = eval (neroCoordinates g) Q)
    (h : ∀ x y : I → NeroSL ℂ, (∀ i, (y i).val = (x i).val ∨ (y i).val = -(x i).val) →
      F x = F y) :
    F ∈ Submodule.span ℂ {f : (I → NeroSL ℂ) → ℂ | ∃ (n : I → ℕ) (a b : ∀ i, Fin (n i) → Fin 2),
      (∀ i, Even (n i)) ∧ f = fun g => ∏ i, ∏ j, (g i).val (a i j) (b i j)} := by
  classical
  have hs := polarSumEval Q (fun _ _ => 1)
    (fun _ => ⟨0,Fin.elim0,Fin.elim0,fun _ => by simp⟩)
  have eq (g : I → NeroSL ℂ) (ε : I → Fin 2) :
      eval (neroCoordinates (fun i => polarFlip (g i) (ε i))) Q = F g := by
    rw [← hQ]
    symm
    apply h
    intro i
    by_cases hi : ε i = 0 <;> simp [polarFlip,hi]
  simp only [eq,Finset.prod_const_one,mul_one,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hs
  have hc : (Fintype.card (I → Fin 2) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have H : (Fintype.card (I → Fin 2) : ℂ) • F ∈ polarMonos I := hs
  exact (inv_smul_smul₀ hc F) ▸ (polarMonos I).smul_mem (Fintype.card (I → Fin 2) : ℂ)⁻¹ H

#print axioms exceptionNeroPolarEven
end
end Q484.Crystal

