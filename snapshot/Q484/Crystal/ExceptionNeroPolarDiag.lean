import Q484.Crystal.ExceptionNeroBinaryPower
import Q484.Crystal.ExceptionNeroPolarGroup
import Q484.Crystal.ExceptionNeroWordCount

namespace Q484.Crystal

theorem exceptionNeroPolarDiag {K J : Type} [Field K] [CharZero K] [Fintype J] [DecidableEq J]
    (β : J → Fin 2) (z : K) :
    ∃ (k : ℕ) (ℓ : (Fin 2 → K) →ₗ[K] K) (c : K), k ≤ Fintype.card J ∧
      (∑ u : J → Fin 2, z ^ neroBinaryWeight u •
        (fun g : NeroSL K => ∏ l, g.val (u l) (β l))) =
      c • (fun g : NeroSL K => ((Polynomial.C (ℓ (fun r => g.val r 0)) +
        Polynomial.C (ℓ (fun r => g.val r 1)) * Polynomial.X)^(Fintype.card J)).coeff k) := by
  let e := (Fintype.equivFin J).symm
  let k := (Finset.univ.filter (fun i => β (e i) = 1)).card
  have hk : k ≤ Fintype.card J := (Finset.card_filter_le _ _).trans_eq (by simp)
  let ℓ : (Fin 2 → K) →ₗ[K] K := LinearMap.proj 0 + z • LinearMap.proj 1
  let w : Fin 2 → K := fun i => if i = 1 then z else 1
  have hw (u : J → Fin 2) : (∏ i, w (u i)) = z ^ neroBinaryWeight u := by
    unfold w neroBinaryWeight
    rw [← Finset.prod_filter, Finset.prod_const]
  have hn : ((Fintype.card J).choose k : K) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hk).ne'
  refine ⟨k, ℓ, ((Fintype.card J).choose k : K)⁻¹, hk, ?_⟩
  funext g
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    exceptionNeroColumnCoeff _ _ _ _ hk, inv_mul_cancel_left₀ hn]
  calc
    _ = ∏ i : J, ∑ r : Fin 2, w r * g.val r (β i) := by
      rw [Fintype.prod_sum (κ := fun _ : J => Fin 2) (fun i r => w r * g.val r (β i))]
      exact Finset.sum_congr rfl fun u _ => by rw [Finset.prod_mul_distrib, hw]
    _ = ∏ i : J, ℓ (fun r => g.val r (β i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.sum_univ_two, ℓ, w]
    _ = _ := by
      rw [← e.prod_comp (fun i => ℓ (fun r => g.val r (β i)))]
      exact exceptionNeroWordCount g.val ℓ (fun i => β (e i))

#print axioms exceptionNeroPolarDiag
end Q484.Crystal
