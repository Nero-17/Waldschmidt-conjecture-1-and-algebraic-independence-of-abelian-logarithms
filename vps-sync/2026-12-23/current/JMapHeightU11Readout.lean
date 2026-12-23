import Q484.Quant.Norm
import Q484.Readout.Functional
namespace Q484.Readout
open MvPolynomial Q484.Quant

theorem u11_readout {ι K L M : Type} [Fintype ι] [DecidableEq ι]
    [Field K] [CharZero K] [FiniteDimensional ℚ K]
    [Field L] [CharZero L] [IsAlgClosure ℚ L] [Fintype (K →ₐ[ℚ] L)]
    [Field M] [CharZero M] (e : L →ₐ[ℚ] M) (σ : K →ₐ[ℚ] L)
    (l : ι → M) (f : MvPolynomial ι K) (hf : f ≠ 0)
    (hl : eval l (MvPolynomial.map (e.comp σ).toRingHom f) = 0) :
    ∃ q : MvPolynomial ι ℚ, q ≠ 0 ∧
      MvPolynomial.map (algebraMap ℚ L) q =
        ∏ ρ : K →ₐ[ℚ] L, MvPolynomial.map ρ.toRingHom f ∧
      q^2 ≠ 0 ∧ aeval l (q^2) = 0 ∧
      let r := (q^2).totalDegree
      2 ≤ r ∧
      ∃ c : (Fin (Fintype.card ι * r) → Unit ⊕ ι ⊕ (ι × ι)) → ℚ,
        ∀ (τ : ℂ) (U : Matrix ι ι ℂ), U.det ≠ 0 →
          U.det ^ r ≠ 0 ∧ ∀ z : ι → ℂ,
            rationalFunctional ℂ c (pureCoordinates _ (periodVector τ U z)) =
              U.det ^ r * aeval z (q^2) := by
  obtain ⟨q,hq,_,he⟩ := conjugateProduct_descent (L := L) f hf le_rfl le_rfl
  have hmap := congrArg (MvPolynomial.map e.toRingHom) he
  rw [map_prod] at hmap
  simp only [MvPolynomial.map_map] at hmap
  rw [show e.toRingHom.comp (algebraMap ℚ L) = algebraMap ℚ M by
        ext x; exact e.commutes x] at hmap
  have hz : aeval l q = 0 := by
    change eval₂ (algebraMap ℚ M) l q = 0
    rw [← eval_map,hmap,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ σ) hl
  have hd : q.totalDegree ≠ 0 := by
    intro h
    have hc := totalDegree_eq_zero_iff_eq_C.mp h
    obtain ⟨a,ha⟩ : ∃ a : ℚ, q = C a := ⟨_,hc⟩
    rw [ha,aeval_C] at hz
    have ha0 := (algebraMap ℚ M).injective (hz.trans (map_zero _).symm)
    exact hq (by rw [ha,ha0,map_zero])
  refine ⟨q,hq,he,pow_ne_zero 2 hq,by rw [map_pow,hz]; norm_num,?_⟩
  intro r
  have hr : 2 ≤ r := by
    unfold r
    rw [sq,totalDegree_mul_of_isDomain hq hq]
    omega
  obtain ⟨c,hc⟩ := exists_rational_functional (q^2) r le_rfl
  exact ⟨hr,c,fun τ U hu => ⟨pow_ne_zero _ hu,hc ℂ τ U⟩⟩
end Q484.Readout
