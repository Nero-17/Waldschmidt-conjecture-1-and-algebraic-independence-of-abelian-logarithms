import JSTowerSupport
namespace Q484.Mixed
open NumberField
open scoped Classical NumberField

variable {F I S : Type} [Field F] [NumberField F] [Fintype I] {d : ℕ}

theorem towerFiniteBad_subset_denominator (J : ℕ)
    (a : S → I → (Fin d → ℕ) → F) (b : FinitePlace F → ℝ)
    (hb : ∀ v, 0 ≤ b v) (denom : I → Finset (FinitePlace F))
    (integral : ∀ i v, v ∉ denom i → ∀ u k, (∑ j, k j) ≤ J → v (a u i k) ≤ 1)
    (v : FinitePlace F) :
    towerFiniteBad J a b v ⊆ Finset.univ.filter (fun i => v ∈ denom i) := by
  intro i hi
  obtain ⟨u,k,hk,hlt⟩ := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
  by_contra hv
  exact (not_lt_of_ge ((integral i v hv u k hk).trans
    (Real.one_le_rpow (by norm_num) (hb v)))) hlt

/-- Each denominator incidence at a fixed place has a distinct slot.
The slot count is the input bound for synchronous sampling. -/
theorem towerFiniteBad_slots (J bound : ℕ)
    (a : S → I → (Fin d → ℕ) → F) (b : FinitePlace F → ℝ)
    (hb : ∀ v, 0 ≤ b v) (denom : I → Finset (FinitePlace F))
    (integral : ∀ i v, v ∉ denom i → ∀ u k, (∑ j, k j) ≤ J → v (a u i k) ≤ 1)
    (slot : FinitePlace F → I → Fin bound)
    (unique : ∀ v i j, v ∈ denom i → v ∈ denom j → slot v i = slot v j → i = j) :
    (∀ v ∉ Finset.univ.biUnion denom, towerFiniteBad J a b v = ∅) ∧
    (∀ v ∈ Finset.univ.biUnion denom, (towerFiniteBad J a b v).card ≤ bound) ∧
    (∀ (v : FinitePlace F) u i, i ∉ towerFiniteBad J a b v →
      ∀ k, (∑ j,k j) ≤ J → v (a u i k) ≤ (2:ℝ)^b v) := by
  refine ⟨towerFiniteBad_outside J a b hb denom integral, ?_, towerFiniteBad_reg J a b⟩
  intro v _
  apply (Finset.card_le_card (towerFiniteBad_subset_denominator J a b hb denom integral v)).trans
  have h := Finset.card_le_card_of_injOn (slot v)
    (s := Finset.univ.filter (fun i => v ∈ denom i))
    (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
    (fun i hi j hj hij => unique v i j (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2 hij)
  simpa using h

#print axioms towerFiniteBad_slots
end Q484.Mixed
