import Mathlib
namespace Q484.Height
open MvPolynomial
noncomputable section
variable {ι E L : Type} [Field E] [Algebra ℚ E] [Field L] [Algebra ℚ L]
  [Algebra E L] [IsScalarTower ℚ E L]

theorem n19_positive_degree (x : ι → L) (f : MvPolynomial ι ℚ)
    (hf : f ≠ 0) (hv : aeval x f = 0) : 0 < f.totalDegree := by
  apply Nat.pos_of_ne_zero
  intro hd
  have hc := totalDegree_eq_zero_iff_eq_C.mp hd
  rw [hc, aeval_C] at hv
  have hz : f.coeff 0 = 0 := (algebraMap ℚ L).injective (hv.trans (map_zero _).symm)
  exact hf (hc.trans (by rw [hz,map_zero]))

theorem n19_galois_product [FiniteDimensional ℚ E] [IsGalois ℚ E]
    (x : ι → L) (f : MvPolynomial ι E) (hf : f ≠ 0) (hv : aeval x f = 0) :
    ∃ g : MvPolynomial ι ℚ, g ≠ 0 ∧ 0 < g.totalDegree ∧ aeval x g = 0 ∧
      MvPolynomial.map (algebraMap ℚ E) g =
        ∏ σ : E ≃ₐ[ℚ] E, MvPolynomial.map σ.toRingEquiv.toRingHom f := by
  classical
  let P := ∏ σ : E ≃ₐ[ℚ] E, MvPolynomial.map σ.toRingEquiv.toRingHom f
  have hP : P ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro σ _
    exact fun h => hf (MvPolynomial.map_injective _ σ.injective (h.trans (map_zero _).symm))
  have fixed (τ : E ≃ₐ[ℚ] E) : MvPolynomial.map τ.toRingEquiv.toRingHom P = P := by
    unfold P
    rw [map_prod]
    refine Fintype.prod_equiv (Equiv.mulLeft τ) _ _ ?_
    intro σ
    rw [MvPolynomial.map_map]
    rfl
  have hmem : P ∈ Set.range (MvPolynomial.map (σ := ι) (algebraMap ℚ E)) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro c hc
    obtain ⟨m,_,rfl⟩ := mem_coeffs_iff.mp hc
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    exact (coeff_map τ.toRingEquiv.toRingHom P m).symm.trans
      (congrArg (fun Q : MvPolynomial ι E => Q.coeff m) (fixed τ))
  obtain ⟨g,hg⟩ := hmem
  have gn : g ≠ 0 := fun h => hP (hg.symm.trans (by rw [h,map_zero]))
  have hpv : aeval x P = 0 := by
    unfold P
    rw [map_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : E ≃ₐ[ℚ] E))
    change aeval x (MvPolynomial.map (RingHom.id E) f) = 0
    rw [MvPolynomial.map_id,hv]
  have compat (q : MvPolynomial ι ℚ) :
      aeval x (MvPolynomial.map (algebraMap ℚ E) q) = aeval x q := by
    induction q using MvPolynomial.induction_on with
    | C a => rw [map_C,aeval_C,aeval_C,← IsScalarTower.algebraMap_apply ℚ E L]
    | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
    | mul_X a i ha => rw [map_mul,map_X,map_mul,map_mul,ha,aeval_X,aeval_X]
  have gv := (compat g).symm.trans ((congrArg (aeval x) hg).trans hpv)
  exact ⟨g,gn,n19_positive_degree x g gn gv,gv,hg⟩

theorem n19_descent [Algebra.IsAlgebraic ℚ E] (x : ι → L)
    (f : MvPolynomial ι E) (hf : f ≠ 0) (hv : aeval x f = 0) :
    ∃ g : MvPolynomial ι ℚ, g ≠ 0 ∧ 0 < g.totalDegree ∧ aeval x g = 0 := by
  by_contra h
  have hi : AlgebraicIndependent ℚ x := by
    apply algebraicIndependent_iff_injective_aeval.mpr
    intro a b hab
    by_contra hne
    have hn := sub_ne_zero.mpr hne
    have hz : aeval x (a-b) = 0 := by rw [map_sub,hab,sub_self]
    exact h ⟨a-b,hn,n19_positive_degree x _ hn hz,hz⟩
  exact hf ((algebraicIndependent_iff_injective_aeval.mp (hi.extendScalars E))
    (hv.trans (map_zero _).symm))

#print axioms n19_galois_product
#print axioms n19_descent
end
end Q484.Height
