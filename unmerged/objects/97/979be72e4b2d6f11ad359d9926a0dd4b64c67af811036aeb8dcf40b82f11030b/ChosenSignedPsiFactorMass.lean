import Q484.HeightGrid.ArchNodes
import Q484.SignedFull.DirectFinalJetPsiEval
import Q484.JointCrystal.ManyArithmeticFinalSlot

namespace Q484.HeightGrid
open Q484.Crystal Q484.Signed.Direct Q484.JointCrystal MvPolynomial

theorem chosen_signed_psi_factor_mass {I J S ι F : Type} [Field F] [CharZero F]
    [Fintype I] [Fintype J] (σ : F →ₐ[ℚ] ℂ) (shift : ℕ)
    {Ψ : MvPolynomial (MarkIndex I J ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J × Bool)) F}
    {D : ℕ} (hD : Ψ.totalDegree ≤ D) {l} (hl : l ∈ Ψ.support) :
    nodeMass σ (1+2*shift) (rename (Sum.inl : MarkIndex I J → FinalParam I J S)
      (monomial (finalJetPsiMark l) (1:F))) ≤ ((1+2*shift : ℕ) : ℝ)^D := by
  classical
  let d := finalJetPsiMark l
  let f := (Sum.inl : MarkIndex I J → FinalParam I J S)
  have hf : Function.Injective f := Sum.inl_injective
  have he (v : MarkIndex I J) : d v = l (.inl v) :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun v : MarkIndex I J => l (.inl v))) v
  have hsub : d.support.image (Sum.inl : MarkIndex I J → MarkIndex I J ⊕ (ι × Fin 3) ⊕ Unit ⊕ (J × Bool)) ⊆ l.support := by
    intro j hj
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hj
    rw [Finsupp.mem_support_iff,← he]
    exact Finsupp.mem_support_iff.mp hv
  have hd : (∑ v ∈ d.support, d v) ≤ D := by
    refine le_trans ?_ ((le_totalDegree hl).trans hD)
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub (f := fun j => l j))
    rw [Finset.sum_image Sum.inl_injective.injOn]
    exact le_of_eq (Finset.sum_congr rfl fun v _ => he v)
  unfold nodeMass
  rw [Finset.sum_eq_single (Finsupp.mapDomain f d)]
  · rw [coeff_rename_mapDomain _ hf, Finsupp.mapDomain_support_of_injective hf,
        Finset.prod_image hf.injOn]
    simp only [d, coeff_monomial, if_true, map_one, norm_one, one_mul,
      Finsupp.mapDomain_apply_of_injective hf, Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ 1+2*shift by omega)) hd
  · intro b hb hne
    obtain ⟨k,rfl,_⟩ := coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hb)
    rw [coeff_rename_mapDomain _ hf]
    simp [coeff_monomial, show k ≠ finalJetPsiMark l from fun h => hne (congrArg _ h),
      show finalJetPsiMark l ≠ k from fun h => hne (congrArg _ h.symm)]
  · intro h
    rw [notMem_support_iff.mp h, map_zero, norm_zero, zero_mul]

#print axioms chosen_signed_psi_factor_mass
end Q484.HeightGrid

