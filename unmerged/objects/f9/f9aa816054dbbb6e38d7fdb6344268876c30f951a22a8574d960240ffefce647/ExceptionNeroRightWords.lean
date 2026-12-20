import Q484.Crystal.ExceptionNeroPeterUnits

namespace Q484.Crystal
open scoped Matrix
variable {K I Ω : Type} [Field K]

theorem exceptionNeroRightWord (g : NeroSL K) (ℓ : (Fin 2 → K) →ₗ[K] K)
    (H : Fin 2 → K) :
    ℓ H = ∑ j, ℓ (fun r => g.val r j) * (g.val⁻¹).mulVec H j := by
  have e : H = ∑ j, (g.val⁻¹).mulVec H j • (fun r => g.val r j) := by
    calc
      H = g.val.mulVec ((g.val⁻¹).mulVec H) := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (by rw [g.property]; exact isUnit_one),
          Matrix.one_mulVec]
      _ = _ := by
        funext r
        simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  exact (congrArg ℓ e).trans (by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm])

/-- The right words vary independently by endpoint. All polarizing
summands remain together inside the same right column. -/
theorem exceptionNeroRightWords [Fintype I] [DecidableEq I] [Fintype Ω]
    (t : I → ℕ) (g : I → NeroSL K) (ℓ : Ω → I → (Fin 2 → K) →ₗ[K] K)
    (c : Ω → K) (H : ∀ i, Fin (t i) → Fin 2 → K) :
    (∑ ω, c ω * ∏ i, ∏ k, ℓ ω i (H i k)) =
      ∑ β : ∀ i, Fin (t i) → Fin 2,
        (∑ ω, c ω * ∏ i, ∏ k, ℓ ω i (fun r => (g i).val r (β i k))) *
        ∏ i, ∏ k, ((g i).val⁻¹).mulVec (H i k) (β i k) := by
  let B := fun (ω : Ω) (i : I) (k : Fin (t i)) (j : Fin 2) =>
    ℓ ω i (fun r => (g i).val r j) * ((g i).val⁻¹).mulVec (H i k) j
  have split (ω : Ω) (i : I) :
      (∏ k, ℓ ω i (H i k)) = ∑ u : Fin (t i) → Fin 2, ∏ k, B ω i k (u k) := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin (t i) => Fin 2) (B ω i)]
    exact Finset.prod_congr rfl fun k _ => exceptionNeroRightWord (g i) (ℓ ω i) (H i k)
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (∀ i, Fin (t i) → Fin 2)))]
  refine Finset.sum_congr rfl ?_
  intro ω _
  simp_rw [split]
  rw [Fintype.prod_sum (κ := fun i => Fin (t i) → Fin 2)
    (fun i u => ∏ k, B ω i k (u k)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => by
    simp only [B, Finset.prod_mul_distrib, mul_assoc]

#print axioms exceptionNeroRightWord
#print axioms exceptionNeroRightWords
end Q484.Crystal
