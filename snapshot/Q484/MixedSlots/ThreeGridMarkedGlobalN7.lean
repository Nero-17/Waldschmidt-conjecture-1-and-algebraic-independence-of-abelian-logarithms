import Q484.MixedSlots.ThreeGridFixedMarkedDenN7
import Q484.MixedSlots.ThreeGridMarkedNormN7

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain
open scoped NumberField

theorem threeGridMarkedGlobalN7 {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    (X Y βP : ι → K) :
    ∃ a : ℕ, 0 < a ∧
      (∀ (C : Type) [NormedField C] [IsUltrametricDist C] (σ : K →+* C) (i : ι),
        ‖(a:C)*σ (X i)‖ ≤ 1 ∧ ‖(a:C)*σ (Y i)‖ ≤ 1 ∧ ‖(a:C)*σ (βP i)‖ ≤ 1) ∧
      ∀ (F A : Type) [Field F] [NumberField F] (σ : K →+* F)
        (N : ℕ) (recv : Set (FinitePlace F)) (exc : FinitePlace F → Finset A)
        (z : A → ι → F) (M : FinitePlace F → Type)
        [∀ v, NormedField (M v)] [∀ v, IsUltrametricDist (M v)] [∀ v, CharZero (M v)]
        (e : ∀ v, F →+* M v) (_ : ∀ v x, ‖e v x‖ = v x),
        (∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
          ‖(a:M v)*e v (σ (X i))‖ ≤ 1 → ‖(a:M v)*e v (σ (Y i))‖ ≤ 1 →
          ∃ βT slope : M v, ‖12*(N:M v)^4*βT‖ ≤ 1 ∧
            ‖(a:M v)*12*(N:M v)^4*slope‖ ≤ 1 ∧
            e v (z g i) = βT + e v (σ (βP i)) - slope) →
        ∀ v ∉ recv, ∀ g, g ∉ exc v → ∀ i,
          v.maximalIdeal.valuation F (((a*(12*N^4):ℕ):F) * z g i) ≤ 1 := by
  obtain ⟨a,ha,h⟩ := threeGridMarkedDenN7
    (fun t : ι × Fin 3 => ![X t.1,Y t.1,βP t.1] t.2)
  have small (C : Type) [NormedField C] [IsUltrametricDist C] (σ : K →+* C) (i : ι) :
      ‖(a:C)*σ (X i)‖ ≤ 1 ∧ ‖(a:C)*σ (Y i)‖ ≤ 1 ∧ ‖(a:C)*σ (βP i)‖ ≤ 1 :=
    ⟨h C σ (i,0), h C σ (i,1), h C σ (i,2)⟩
  refine ⟨a,ha,small,?_⟩
  intro F A _ _ σ N recv exc z M _ _ _ e he data
  apply threeGridMarkedNormN7 a N recv exc z e he
  intro v hv g hg i
  obtain ⟨hx,hy,hp⟩ := small (M v) ((e v).comp σ) i
  obtain ⟨t,s,ht,hs,law⟩ := data v hv g hg i hx hy
  exact ⟨t,e v (σ (βP i)),s,ht,hp,hs,law⟩

#print axioms threeGridMarkedGlobalN7
end Q484.ChartPhysical
