import Q484.Local.MaximalDen
import Q484.Local.RegisterCost

namespace Q484.MixedSlots
open Q484.Local Q484.Smooth NumberField IsDedekindDomain
open scoped NumberField

theorem threeShiftLocalDenN6 {F Y X : Type} [Field F] [NumberField F]
    (values : Y → X → F) (raw : Y → Ideal (𝓞 F)) (joint : Ideal (𝓞 F))
    (hne : ∀ y, raw y ≠ ⊥) (clear : ∀ y x, IdealClears (raw y) (values y x))
    (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset Y)
    (good : ∀ v ∉ recv, ∀ y, y ∉ exc v → ∃ a : 𝓞 F,
      v.maximalIdeal.intValuation a = 1 ∧
      ∀ x, IdealClears joint (algebraMap (𝓞 F) F a * values y x)) :
    let rowDen := fun y => maximalDen (values y)
    (∀ y, rowDen y ≠ ⊥) ∧ (∀ y x, IdealClears (rowDen y) (values y x)) ∧
    (∀ y, normalizedLogNorm (rowDen y) ≤ normalizedLogNorm (raw y)) ∧
    ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ n : ℕ,
      rowDen y ≤ v.maximalIdeal.asIdeal ^ n → joint ≤ v.maximalIdeal.asIdeal ^ n := by
  intro rowDen
  refine ⟨fun y => maximalDen_ne_bot (hne y) (clear y),
    fun y => maximalDen_clears (values y),
    fun y => normalizedLogNorm_antitone (hne y) (le_maximalDen (clear y)), ?_⟩
  intro v hv y hy n h b hb
  obtain ⟨a,ha,localClear⟩ := good v hv y hy
  have hba : b*a ∈ rowDen y := by
    intro x
    rw [map_mul, mul_assoc]
    exact localClear x b hb
  have bound := (v.maximalIdeal.intValuation_le_pow_iff_mem (b*a) n).2 (h hba)
  rw [map_mul, ha, mul_one] at bound
  exact (v.maximalIdeal.intValuation_le_pow_iff_mem b n).1 bound

#print axioms threeShiftLocalDenN6
end Q484.MixedSlots
