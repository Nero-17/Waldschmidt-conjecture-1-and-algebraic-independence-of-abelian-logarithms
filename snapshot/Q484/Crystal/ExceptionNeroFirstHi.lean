import Q484.MixedSlots.PolynomialH

namespace Q484.Crystal.NeroFirstCopy
open Q484.General Q484.MixedSlots MvPolynomial Matrix
variable {ι κ F L : Type} [Fintype κ] [DecidableEq κ] [Field F] [Field L]

private theorem evalAtBase (σ : F →+* ℂ) (a : ι → F) (f : MvPolynomial ι F) :
    σ (eval a f) = eval₂Hom σ (σ ∘ a) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp only [map_mul,eval_X,eval₂Hom_X',hf,Function.comp_apply]

theorem firstHi [Infinite F] (k : ℕ) (K₀ : Matrix κ κ (MvPolynomial ι F))
    (e₀ : (Fin k → κ) → F) (σ : F →+* ℂ) (D : Matrix κ κ ℂ)
    (hD : D.det ≠ 0) (f : MvPolynomial ι F) (τ : F →+* L) (Γ : ι → L)
    (hΓ : (K₀.map (eval₂Hom τ Γ)).det = 1) (hz : eval₂Hom τ Γ f = 0)
    (Φ : ((Fin k → κ) → ℂ) →ₗ[ℂ] ℂ)
    (read : ∀ z, Φ (slotPolynomialSample k K₀ e₀ σ D z) = eval₂Hom σ z f)
    (a : ι → F) (ha : eval₂Hom σ (σ ∘ a) f ≠ 0) :
    ∃ b : ι → F, LinearIndependent ℂ
      ![slotPolynomialSample k K₀ e₀ σ D (σ ∘ a),slotPolynomialSample k K₀ e₀ σ D (σ ∘ b)] := by
  classical
  let Y := slotPolynomialSample k K₀ e₀ σ D
  let P := (tensorMatrix k K₀).mulVec (fun i => C (e₀ i))
  have pe (i) : eval₂Hom τ Γ (P i) =
      (tensorMatrix k (K₀.map (eval₂Hom τ Γ))).mulVec (τ ∘ e₀) i := by
    simp only [P,mulVec,dotProduct,tensorMatrix,of_apply,map_sum,map_mul,map_prod,
      eval₂Hom_C,Matrix.map_apply,Function.comp_apply]
  have base (b : ι → F) : Y (σ ∘ b) =
      (tensorMatrix k D).mulVec (fun i => σ (eval b (P i))) := by
    change (tensorMatrix k (D * K₀.map (eval₂Hom σ (σ ∘ b)))).mulVec (σ ∘ e₀) = _
    rw [tensorMatrix_mul, ← mulVec_mulVec]
    apply congrArg (tensorMatrix k D).mulVec
    funext i
    rw [evalAtBase]
    simp only [P,mulVec,dotProduct,tensorMatrix,of_apply,map_sum,map_mul,map_prod,
      eval₂Hom_C,Matrix.map_apply,Function.comp_apply]
  have ne : (τ ∘ e₀) ≠ 0 := by
    intro h
    have he : σ ∘ e₀ = 0 := by
      funext i
      have hi : τ (e₀ i) = 0 := congrFun h i
      rw [Function.comp_apply, (map_eq_zero_iff τ τ.injective).mp hi, map_zero]
      rfl
    apply ha
    rw [← read]
    change Φ ((tensorMatrix k _).mulVec (σ ∘ e₀)) = 0
    rw [he,mulVec_zero,map_zero]
  have cancel {E : Type} [Field E] (A : Matrix κ κ E) (hn : A.det ≠ 0)
      (v : (Fin k → κ) → E) (hv : (tensorMatrix k A).mulVec v = 0) : v = 0 := by
    have h := congrArg ((tensorMatrix k A)⁻¹).mulVec hv
    rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (tensorMatrix_det_ne_zero k A hn)), one_mulVec, mulVec_zero] at h
    exact h
  obtain ⟨i,hi⟩ : ∃ i, eval₂Hom τ Γ (P i) ≠ 0 := by
    by_contra! h
    apply ne
    apply cancel (K₀.map (eval₂Hom τ Γ)) (by rw [hΓ]; exact one_ne_zero)
    funext i
    exact (pe i).symm.trans (h i)
  have ha' : eval a f ≠ 0 := by
    intro h
    exact ha ((evalAtBase σ a f).symm.trans (by rw [h,map_zero]))
  obtain ⟨b,hb⟩ : ∃ b : ι → F, eval a f * eval b (P i) ≠ eval a (P i) * eval b f := by
    by_contra! h
    have eq : C (eval a f) * P i = C (eval a (P i)) * f := by
      apply MvPolynomial.funext
      intro b
      simpa only [map_mul,eval_C] using h b
    have hc := congrArg (eval₂Hom τ Γ) eq
    simp only [map_mul,eval₂Hom_C,hz,mul_zero] at hc
    exact (mul_ne_zero ((map_ne_zero_iff τ τ.injective).mpr ha') hi) hc
  refine ⟨b,Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc r
  change ∑ j, c j • ![Y (σ ∘ a), Y (σ ∘ b)] j = 0 at hc
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hc
  have h1 := congrArg Φ hc
  simp only [map_add,map_smul,map_zero,smul_eq_mul,Y,read,← evalAtBase] at h1
  rw [base,base] at hc
  have h0 : (tensorMatrix k D).mulVecLin
      (c 0 • (fun j => σ (eval a (P j))) + c 1 • (fun j => σ (eval b (P j)))) = 0 := by
    rw [map_add,map_smul,map_smul]
    exact hc
  have h2 := congrFun (cancel D hD _ h0) i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h2
  have hd : σ (eval a f) * σ (eval b (P i)) - σ (eval a (P i)) * σ (eval b f) ≠ 0 := by
    rw [← map_mul,← map_mul,sub_ne_zero]
    exact σ.injective.ne hb
  refine (mul_eq_zero.mp (show c r * _ = 0 from ?_)).resolve_right hd
  fin_cases r
  · change c 0 * _ = 0
    linear_combination σ (eval b (P i)) * h1 - σ (eval b f) * h2
  · change c 1 * _ = 0
    linear_combination σ (eval a f) * h2 - σ (eval a (P i)) * h1

#print axioms firstHi
end Q484.Crystal.NeroFirstCopy
