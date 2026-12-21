import Q484.CrystalFull.Deuring72TracePoly

namespace Q484.Crystal
open MvPolynomial

theorem deuring72_descend_fraction {K L σ ι T F : Type*}
    [Field K] [Field L] [Algebra K L] [Field F]
    (x : T → σ → K) (y : T → ι → K)
    (P : ι → MvPolynomial σ L) (Q : MvPolynomial σ L)
    (t₀ : T) (nz : eval (algebraMap K L ∘ x t₀) Q ≠ 0)
    (values : ∀ t i, eval (algebraMap K L ∘ x t) (P i) =
      algebraMap K L (y t i) * eval (algebraMap K L ∘ x t) Q)
    (generic : MvPolynomial σ L →+* F)
    (dense : ∀ f, generic f = 0 ↔ ∀ t, eval (algebraMap K L ∘ x t) f = 0) :
    ∃ (p : ι → MvPolynomial σ K) (q : MvPolynomial σ K),
      generic (MvPolynomial.map (algebraMap K L) q) ≠ 0 ∧
      ∀ i, generic (P i) / generic Q =
        generic (MvPolynomial.map (algebraMap K L) (p i)) /
          generic (MvPolynomial.map (algebraMap K L) q) := by
  obtain ⟨p,q,hq,hp⟩ := deuring72_descend_values x y P Q t₀ nz values
  have base (t : T) (r : MvPolynomial σ K) :
      eval (algebraMap K L ∘ x t) (MvPolynomial.map (algebraMap K L) r) =
        algebraMap K L (eval (x t) r) := by
    induction r using MvPolynomial.induction_on with
    | C c => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul_X a i ha =>
      simp only [map_mul, MvPolynomial.map_X, eval_X, ha, Function.comp_apply]
  have hQ : generic Q ≠ 0 := fun h => nz ((dense Q).mp h t₀)
  have hn : generic (MvPolynomial.map (algebraMap K L) q) ≠ 0 := by
    intro h
    have he := (dense _).mp h t₀
    rw [base, hq, map_one] at he
    exact one_ne_zero he
  refine ⟨p,q,hn,?_⟩
  intro i
  apply (div_eq_div_iff hQ hn).mpr
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub]
  apply (dense _).mpr
  intro t
  rw [map_sub, map_mul, map_mul, values, base, base, hp, map_mul]
  ring

end Q484.Crystal
