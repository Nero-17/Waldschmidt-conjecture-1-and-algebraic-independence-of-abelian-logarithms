import JPTorSample

open scoped Classical
namespace Q484.Local
variable {Row Grid : Type} [Fintype Row] [Fintype Grid] {n k draws : ℕ}
    (v : Row ≃ (Fin (n+1) → Grid)) (e : Fin k ↪ Fin draws) (i : Fin (n+1))
    (P : (Fin k → Grid) → Prop)

theorem fwMarkedSample_count :
    (Finset.univ.filter (fun x : Fin draws → Row => P (fun j => v (x (e j)) i))).card =
      (Finset.univ.filter P).card *
        Fintype.card ((Fin k → Fin n → Grid) × (Fin (draws-k) → Row)) := by
  classical
  rw [← Finset.card_univ (α := (Fin k → Fin n → Grid) × (Fin (draws-k) → Row)),
    ← Finset.card_product]
  apply Finset.card_bij (fun x _ => fwMarkedSample v e i x)
  · intro x hx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩,
       Finset.mem_univ _⟩
  · intro x _ y _ h
    exact (fwMarkedSample v e i).injective h
  · intro y hy
    refine ⟨(fwMarkedSample v e i).symm y, ?_, (fwMarkedSample v e i).apply_symm_apply y⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change P ((fwMarkedSample v e i) ((fwMarkedSample v e i).symm y)).1
    rw [Equiv.apply_symm_apply]
    exact (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2

theorem fwMarkedSample_ratio {N C : ℕ}
    (hc : (Finset.univ.filter P).card * N ^ 2 ≤ C * Fintype.card Grid ^ k) :
    (Finset.univ.filter (fun x : Fin draws → Row => P (fun j => v (x (e j)) i))).card *
      N ^ 2 ≤ C * Fintype.card (Fin draws → Row) := by
  have ht : Fintype.card (Fin draws → Row) = Fintype.card Grid ^ k *
      Fintype.card ((Fin k → Fin n → Grid) × (Fin (draws-k) → Row)) := by
    rw [Fintype.card_congr (fwMarkedSample v e i), Fintype.card_prod,
      Fintype.card_fun, Fintype.card_fin]
  rw [fwMarkedSample_count v e i P, ht, mul_right_comm, ← mul_assoc C]
  exact Nat.mul_le_mul_right _ hc
end Q484.Local
