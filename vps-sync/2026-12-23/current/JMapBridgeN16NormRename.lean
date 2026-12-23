import JMapHeightN16Height

namespace Q484.Quant
open MvPolynomial
open scoped Classical

variable {α K L : Type} [Fintype α] [Field K] [CharZero K]
  [FiniteDimensional ℚ K] [Field L] [CharZero L] [IsAlgClosure ℚ L]
  [Fintype (K →ₐ[ℚ] L)]

private theorem n16RenamedBound {β : Type} (e : α ↪ β)
    (q : MvPolynomial α ℤ) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ m, |(q.coeff m : ℝ)| ≤ B) :
    ∀ m, |((rename e q).coeff m : ℝ)| ≤ B := by
  intro m
  by_cases hm : (rename e q).coeff m = 0
  · simpa only [hm,Int.cast_zero,abs_zero] using hB
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e q m hm
  rw [coeff_rename_mapDomain e e.injective]
  exact bound a

def N16RenamedNorm (W : Type) [Field W] [CharZero W] [Fintype (K →ₐ[ℚ] W)]
    {β : Type} (e : α ↪ β) (f : MvPolynomial α K) (D : ℕ)
    (q : MvPolynomial α ℤ) (r d : ℕ) (H : ℝ) : Prop :=
  let Q := rename e q
  let N := normHeightExponent (Fintype.card α) r d
  (∀ τ : K →ₐ[ℚ] W, rename e (MvPolynomial.map τ.toRingHom (C (D : K) * f)) =
      MvPolynomial.map τ.toRingHom (C (D : K) * rename e f)) ∧
  MvPolynomial.map (algebraMap ℤ W) Q =
      ∏ τ : K →ₐ[ℚ] W, MvPolynomial.map τ.toRingHom (C (D : K) * rename e f) ∧
  Q ≠ 0 ∧ Q.totalDegree ≤ d*r ∧
  (∀ m, |(Q.coeff m : ℝ)| ≤ H ^ N) ∧
  rename e (q + q) = Q + Q ∧ Q + Q ≠ 0 ∧ (Q + Q).totalDegree ≤ d*r ∧
  (∀ m, |((Q + Q).coeff m : ℝ)| ≤ H ^ (N + 1)) ∧
  ∀ (M : Type) [Field M] (σ : K →+* M) (z : β → M),
    eval z (MvPolynomial.map σ (rename e f)) = eval (z ∘ e) (MvPolynomial.map σ f) ∧
    eval z (MvPolynomial.map (algebraMap ℤ M) Q) =
      eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ M) q) ∧
    eval z (MvPolynomial.map (algebraMap ℤ M) (Q + Q)) =
      eval (z ∘ e) (MvPolynomial.map (algebraMap ℤ M) (q + q))

/- Conditional input for Q484Recovery133.uniformSubfamily133 at the coefficient
field step after Q484Recovery132. Supply the original subfamily polynomial,
its support height estimates and the common field degree bound there, choose
the auxiliary algebraic closure and complex embedding, and use the same d*r
threshold in N16. The integral lower bound and the local comparison with the
selected factor still belong to that call site. -/
theorem n16NormRename [Nonempty α] (ec : L →+* ℂ) {r d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (f : MvPolynomial α K) (H : ℝ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) (hH : 2 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) :
    ∃ (D : ℕ) (q : MvPolynomial α ℤ), D ≠ 0 ∧
      MvPolynomial.map (algebraMap ℤ L) q =
        ∏ τ : K →ₐ[ℚ] L, MvPolynomial.map τ.toRingHom (C (D : K) * f) ∧
      q ≠ 0 ∧ q.totalDegree ≤ d*r ∧
      (∀ m, |(q.coeff m : ℝ)| ≤ H ^ normHeightExponent (Fintype.card α) r d) ∧
      q + q ≠ 0 ∧ (q + q).totalDegree ≤ d*r ∧
      (∀ m, |((q + q).coeff m : ℝ)| ≤ H ^ (normHeightExponent (Fintype.card α) r d + 1)) ∧
      (∀ (g : ℕ) (T : Type) (e : α ↪ (Fin g ⊕ T)), N16RenamedNorm L e f D q r d H) ∧
      N16RenamedNorm L (⟨Sum.inr,Sum.inr_injective⟩ : α ↪ (Fin 0 ⊕ α)) f D q r d H := by
  obtain ⟨D,q,hD,prod,nz,deg,bound,nz₂,deg₂,bound₂⟩ := n16_height ec hd f H hf hr hH hw
  refine ⟨D,q,hD,prod,nz,deg,bound,nz₂,deg₂,bound₂,?_⟩
  have all (β : Type) (e : α ↪ β) : N16RenamedNorm L e f D q r d H := by
    have factor (τ : K →ₐ[ℚ] L) :
        rename e (MvPolynomial.map τ.toRingHom (C (D : K) * f)) =
        MvPolynomial.map τ.toRingHom (C (D : K) * rename e f) := by
      rw [← MvPolynomial.map_rename, map_mul (rename e), rename_C]
    have keep (p : MvPolynomial α ℤ) (hp : p ≠ 0) : rename e p ≠ 0 :=
      fun h => hp (rename_injective (R := ℤ) e e.injective (h.trans (map_zero _).symm))
    have h₀ : 0 ≤ H := le_trans (by norm_num) hH
    unfold N16RenamedNorm
    intro Q N
    refine ⟨factor,?_,keep q nz,(totalDegree_rename_le e q).trans deg,
      n16RenamedBound e q (pow_nonneg h₀ _) bound,map_add (rename e) q q,?_⟩
    · change MvPolynomial.map _ (rename e q) = _
      rw [MvPolynomial.map_rename,prod,map_prod]
      exact Finset.prod_congr rfl (fun τ _ => factor τ)
    have twice : Q + Q = rename e (q + q) := (map_add (rename e) q q).symm
    rw [twice]
    refine ⟨keep _ nz₂,(totalDegree_rename_le e _).trans deg₂,
      n16RenamedBound e _ (pow_nonneg h₀ _) bound₂,?_⟩
    intro M inst σ z
    change _ ∧ eval z (MvPolynomial.map (algebraMap ℤ M) (rename e q)) = _ ∧ _
    exact ⟨by rw [MvPolynomial.map_rename, eval_rename],
      by rw [MvPolynomial.map_rename, eval_rename], by rw [MvPolynomial.map_rename, eval_rename]⟩
  exact ⟨fun g T e => all _ e,all _ _⟩

#print axioms n16NormRename
end Q484.Quant
