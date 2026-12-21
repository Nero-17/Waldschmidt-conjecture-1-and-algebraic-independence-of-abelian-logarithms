import Mathlib

namespace Q484.Crystal

theorem exceptionNeroWordCount {K : Type} [Field K] {t : ℕ}
    (g : Matrix (Fin 2) (Fin 2) K) (ℓ : (Fin 2 → K) →ₗ[K] K)
    (β : Fin t → Fin 2) :
    let k := (Finset.univ.filter (fun j => β j = 1)).card
    (∏ j, ℓ (fun r => g r (β j))) =
      ℓ (fun r => g r 0)^(t-k) * ℓ (fun r => g r 1)^k := by
  intro k
  have hc : (Finset.univ.filter (fun j => ¬ β j = 1)).card = t-k := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => β j = 1)
    rw [Finset.card_univ,Fintype.card_fin] at h
    unfold k
    omega
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j => β j = 1),
    mul_comm]
  congr 1
  · rw [← hc,← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hn := (Finset.mem_filter.mp hj).2
    have hz : β j = 0 := by omega
    rw [hz]
  · unfold k
    rw [← Finset.prod_const]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.mp hj).2]

#print axioms exceptionNeroWordCount
end Q484.Crystal
