import JMapBridgeN16NormRename

namespace Q484.Quant
open MvPolynomial
open scoped Classical
set_option maxHeartbeats 2000000

variable {α K L : Type} [Fintype α] [Field K] [CharZero K]
  [FiniteDimensional ℚ K] [Field L] [CharZero L] [IsAlgClosure ℚ L]
  [Fintype (K →ₐ[ℚ] L)]

private theorem n16TransportBound {β : Type} (e : α ↪ β)
    (q : MvPolynomial α ℤ) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ m, |(q.coeff m : ℝ)| ≤ B) :
    ∀ m, |((rename e q).coeff m : ℝ)| ≤ B := by
  intro m
  by_cases hm : (rename e q).coeff m = 0
  · simpa only [hm,Int.cast_zero,abs_zero] using hB
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e q m hm
  rw [coeff_rename_mapDomain e e.injective]
  exact bound a

private theorem n16TransportIntegral {β : Type} (e : α ↪ β)
    (g : MvPolynomial α K) (hi : ∀ m, IsIntegral ℤ (g.coeff m)) :
    ∀ m, IsIntegral ℤ ((rename e g).coeff m) := by
  intro m
  by_cases hm : (rename e g).coeff m = 0
  · rw [hm]
    exact isIntegral_zero
  obtain ⟨a,rfl,_⟩ := coeff_rename_ne_zero e g m hm
  rw [coeff_rename_mapDomain e e.injective]
  exact hi a

/-- At Q484Recovery133.uniformSubfamily133 after 132, supply the original
nonempty subfamily embedding e, its polynomial f, degree and support height
bounds hr,hw,hH,hf and field degree hd. Instantiate ec with the common
complex embedding, z with the full tuple and τ,σ with the actual place
and selected conjugate. Use this one D,q in N16.uniformFieldMeasure_iff
at the integral input of degree d*r, including the doubled polynomial.
Replace these parameters by the restored subfamily data and recheck the
integral lower bound and the eighth16QuotientMixed call there. -/
theorem n16IntegralNormTransport (ec : L →+* ℂ) {r d : ℕ}
    (hd : Module.finrank ℚ K ≤ d) (f : MvPolynomial α K) (H : ℝ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) (hH : 2 ≤ H)
    (hw : ∀ m ∈ f.support, WeilHeightLE (f.coeff m) H d) :
    ∃ (D : ℕ) (q : MvPolynomial α ℤ), D ≠ 0 ∧
      (∀ m, IsIntegral ℤ ((C (D : K) * f).coeff m)) ∧
      MvPolynomial.map (algebraMap ℤ L) q =
        ∏ τ : K →ₐ[ℚ] L, MvPolynomial.map τ.toRingHom (C (D : K) * f) ∧
      q ≠ 0 ∧ q.totalDegree ≤ d*r ∧
      (∀ m, |(q.coeff m : ℝ)| ≤ H ^ normHeightExponent (Fintype.card α) r d) ∧
      q + q ≠ 0 ∧ (q + q).totalDegree ≤ d*r ∧
      (∀ m, |((q + q).coeff m : ℝ)| ≤ H ^ (normHeightExponent (Fintype.card α) r d + 1)) ∧
      ∀ (β : Type) (e : α ↪ β),
        N16RenamedNorm L e f D q r d H ∧
        (∀ m, IsIntegral ℤ ((C (D : K) * rename e f).coeff m)) ∧
        ∀ (M : Type) [NormedField M] [CharZero M] [IsUltrametricDist M] (z : β → M),
          ∃ B : ℝ, 1 ≤ B ∧ ∀ (τ : L →+* M) (σ : K →ₐ[ℚ] L),
            let v := eval z (MvPolynomial.map (τ.comp σ.toRingHom) (rename e f))
            let Q := rename e q
            let w := eval z (MvPolynomial.map (algebraMap ℤ M) Q)
            let fac := fun i : K →ₐ[ℚ] L =>
              eval z (MvPolynomial.map (τ.comp i.toRingHom) (C (D : K) * rename e f))
            w = ∏ i, fac i ∧ fac σ = (D : M) * v ∧
            (∀ i, ‖fac i‖ ≤ B) ∧
            (∀ c : M, ‖c‖ ≤ 1 → ‖c * w‖ ≤ ‖v‖ * B ^ (Fintype.card (K →ₐ[ℚ] L) - 1)) ∧
            ‖w‖ ≤ ‖v‖ * B^d ∧
            ‖eval z (MvPolynomial.map (algebraMap ℤ M) (Q + Q))‖ ≤ ‖v‖ * B^d := by
  classical
  have hcard : Fintype.card (K →ₐ[ℚ] L) ≤ d := by
    letI : IsAlgClosed L := IsAlgClosure.isAlgClosed ℚ
    rw [← Nat.card_eq_fintype_card, ← Field.finSepDegree_eq_of_isAlgClosed ℚ K L]
    exact (Field.finSepDegree_le_finrank ℚ K).trans hd
  obtain ⟨D,hD,hg,hdeg,hi,hbound⟩ := clearForNorm f hf hr hH hw
  let g := C (D : K) * f
  obtain ⟨q,hq,hqd,hmap⟩ := conjugateProduct_integer (L := L) g hg hi hd hdeg
  have hb : ∀ m, |(q.coeff m : ℝ)| ≤ H ^ normHeightExponent (Fintype.card α) r d := by
    intro m
    rw [← conjugateProduct_coeff_abs ec q g hmap m]
    exact hbound (fun σ : K →ₐ[ℚ] L => ec.comp σ.toRingHom) hcard m
  have nz₂ : q + q ≠ 0 := by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) hq
  have deg₂ : (q + q).totalDegree ≤ d*r :=
    (totalDegree_add _ _).trans (max_le hqd hqd)
  have bound₂ : ∀ m, |((q + q).coeff m : ℝ)| ≤ H ^
      (normHeightExponent (Fintype.card α) r d + 1) := by
    intro m
    rw [MvPolynomial.coeff_add,Int.cast_add,← two_mul,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<2),pow_succ,mul_comm (H ^ _)]
    exact mul_le_mul hH (hb m) (abs_nonneg _) (by linarith)
  refine ⟨D,q,hD,hi,hmap,hq,hqd,hb,nz₂,deg₂,bound₂,?_⟩
  intro β e
  have renamed : N16RenamedNorm L e f D q r d H := by
    have factor (τ : K →ₐ[ℚ] L) :
        rename e (MvPolynomial.map τ.toRingHom (C (D : K) * f)) =
        MvPolynomial.map τ.toRingHom (C (D : K) * rename e f) := by
      rw [← MvPolynomial.map_rename, map_mul (rename e), rename_C]
    have keep (p : MvPolynomial α ℤ) (hp : p ≠ 0) : rename e p ≠ 0 :=
      fun h => hp (rename_injective (R := ℤ) e e.injective (h.trans (map_zero _).symm))
    have h₀ : 0 ≤ H := le_trans (by norm_num) hH
    unfold N16RenamedNorm
    intro Q N
    refine ⟨factor,?_,keep q hq,(totalDegree_rename_le e q).trans hqd,
      n16TransportBound e q (pow_nonneg h₀ _) hb,map_add (rename e) q q,?_⟩
    · change MvPolynomial.map _ (rename e q) = _
      rw [MvPolynomial.map_rename,hmap,map_prod]
      exact Finset.prod_congr rfl (fun τ _ => factor τ)
    have twice : Q + Q = rename e (q + q) := (map_add (rename e) q q).symm
    rw [twice]
    refine ⟨keep _ nz₂,(totalDegree_rename_le e _).trans deg₂,
      n16TransportBound e _ (pow_nonneg h₀ _) bound₂,?_⟩
    intro M inst σ z
    change _ ∧ eval z (MvPolynomial.map (algebraMap ℤ M) (rename e q)) = _ ∧ _
    exact ⟨by rw [MvPolynomial.map_rename, eval_rename],
      by rw [MvPolynomial.map_rename, eval_rename], by rw [MvPolynomial.map_rename, eval_rename]⟩
  have cleared : C (D : K) * rename e f = rename e g := by
    unfold g
    rw [map_mul (rename e),rename_C]
  refine ⟨renamed,?_,?_⟩
  · rw [cleared]
    exact n16TransportIntegral e g hi
  intro M _ _ _ z
  obtain ⟨B,hB,ev⟩ := integral_eval_bound (z ∘ e) r
  refine ⟨B,hB,?_⟩
  intro τ σ v Q w fac
  have prod : w = ∏ i, fac i :=
    conjugateProduct_eval τ z Q (C (D : K) * rename e f) renamed.2.1
  have selected : fac σ = (D : M) * v := by simp [fac,v]
  have other (i : K →ₐ[ℚ] L) : ‖fac i‖ ≤ B := by
    unfold fac
    rw [cleared,MvPolynomial.map_rename,eval_rename]
    apply ev
    · rw [normDegree_map]
      exact hdeg
    · intro m
      rw [coeff_map]
      exact map_isIntegral_int (τ.comp i.toRingHom) (hi m)
  have loss (c : M) (hc : ‖c‖ ≤ 1) :
      ‖c * w‖ ≤ ‖v‖ * B ^ (Fintype.card (K →ₐ[ℚ] L) - 1) := by
    rw [prod,← Finset.card_univ]
    exact normProduct_loss Finset.univ σ (Finset.mem_univ σ) fac c (D : M) v hc
      (by simpa using IsUltrametricDist.norm_intCast_le_one M (D : ℤ))
      selected B (fun i _ _ => other i)
  have weak (c : M) (hc : ‖c‖ ≤ 1) : ‖c * w‖ ≤ ‖v‖ * B^d :=
    (loss c hc).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hB ((Nat.sub_le _ _).trans hcard)) (norm_nonneg _))
  refine ⟨prod,selected,other,loss,?_,?_⟩
  · simpa only [one_mul] using weak 1 (by simp)
  · have two : ‖(2 : M)‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_intCast_le_one M (2 : ℤ)
    rw [map_add,map_add,← two_mul]
    exact weak 2 two

#print axioms n16IntegralNormTransport
end Q484.Quant
