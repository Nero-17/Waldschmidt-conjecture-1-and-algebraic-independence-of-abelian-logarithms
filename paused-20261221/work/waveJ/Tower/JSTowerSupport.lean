import JQTowerSample
namespace Q484.Mixed
open NumberField
open scoped Classical NumberField
variable {F I S : Type} [Field F] [NumberField F] [Fintype I] {d : ℕ}
noncomputable def towerFiniteBad (J : ℕ) (a : S → I → (Fin d → ℕ) → F)
    (b : FinitePlace F → ℝ) (v : FinitePlace F) : Finset I :=
  Finset.univ.filter fun i => ∃ u k, (∑ j, k j) ≤ J ∧ (2:ℝ)^b v < v (a u i k)

theorem towerFiniteBad_outside (J : ℕ) (a : S → I → (Fin d → ℕ) → F)
    (b : FinitePlace F → ℝ) (hb : ∀ v, 0 ≤ b v)
    (denom : I → Finset (FinitePlace F))
    (integral : ∀ i v, v ∉ denom i → ∀ u k, (∑ j, k j) ≤ J → v (a u i k) ≤ 1) :
    ∀ v ∉ Finset.univ.biUnion denom, towerFiniteBad J a b v = ∅ := by
  intro v hv
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨u,k,hk,hlt⟩ := (Finset.mem_filter.mp hi).2
  have hvi : v ∉ denom i := fun h => hv (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
  exact (not_lt_of_ge ((integral i v hvi u k hk).trans
    (Real.one_le_rpow (by norm_num) (hb v)))) hlt

theorem towerFiniteBad_reg (J : ℕ) (a : S → I → (Fin d → ℕ) → F)
    (b : FinitePlace F → ℝ) (v : FinitePlace F) (u : S) (i : I)
    (hi : i ∉ towerFiniteBad J a b v) (k : Fin d → ℕ) (hk : (∑ j,k j) ≤ J) :
    v (a u i k) ≤ (2:ℝ)^b v := by
  exact le_of_not_gt fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,k,hk,h⟩)
end Q484.Mixed
