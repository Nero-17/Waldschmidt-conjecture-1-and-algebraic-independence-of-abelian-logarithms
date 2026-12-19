import Q484.Local.LocalizeDen
import Q484.Smooth.Principal

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain Q484.Local Q484.Smooth
open scoped NumberField

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]

theorem threeGridMovingUnitN7 (v : FinitePlace K) (z : ι → K) (N : ℕ)
    (h : ∀ i, v.maximalIdeal.valuation K (((12*N^4:ℕ):K) * z i) ≤ 1) :
    ∃ a : 𝓞 K, v.maximalIdeal.intValuation a = 1 ∧
      ∀ i, IsIntegral ℤ (((12*N^4:ℕ):K) * (algebraMap (𝓞 K) K a * z i)) := by
  obtain ⟨a,ha,b,hb⟩ := localizeDen v.maximalIdeal (fun i => ((12*N^4:ℕ):K) * z i) h
  refine ⟨a,(v.maximalIdeal.intValuation_eq_one_iff_mem_primeCompl a).mpr ha,?_⟩
  intro i
  rw [mul_left_comm,hb i]
  exact (b i).property

theorem threeGridMovingUnitClearN7 (v : FinitePlace K) (z : ι → K) (N : ℕ)
    (h : ∀ i, v.maximalIdeal.valuation K (((12*N^4:ℕ):K) * z i) ≤ 1) :
    ∃ a : 𝓞 K, v.maximalIdeal.intValuation a = 1 ∧
      ∀ i, IdealClears (Ideal.span {((12*N^4:ℕ):𝓞 K)}) (algebraMap (𝓞 K) K a * z i) := by
  obtain ⟨a,ha,hz⟩ := threeGridMovingUnitN7 v z N h
  exact ⟨a,ha,fun i => idealClears_natCast (hz i)⟩

#print axioms threeGridMovingUnitN7
#print axioms threeGridMovingUnitClearN7
end Q484.ChartPhysical
